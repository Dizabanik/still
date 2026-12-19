#!/usr/bin/env python3
"""Verify generated class bindings against a C++ library with a real object model."""
import os
from pathlib import Path
import shutil
import sys
import tempfile

from test_c_struct_layout import IMPORTER, run
from test_support import invoke


HEADER = """
#pragma once
#include <vector>
namespace metrics {
class Statistics {
public:
    int multiplier() const noexcept { return 3; }
};
class Counter : public virtual Statistics {
    std::vector<int> values;
public:
    explicit Counter(int initial);
    Counter(int first, int second);
    Counter(const Counter&) = delete;
    virtual ~Counter() noexcept;
    virtual int total() const noexcept;
    void add(int amount);
    int add(double amount);
    signed char repeat(signed char value) const noexcept;
    bool nonempty() const noexcept;
    int checked(int value) const;
    static int destroyed() noexcept;
private:
    void secret();
};
template <typename Scalar>
class Box {
    Scalar value;
public:
    explicit Box(Scalar input) noexcept : value(input) {}
    Scalar get() const noexcept { return value; }
};
class Token {
    int number;
public:
    explicit Token(int value) noexcept : number(value) {}
    Token(const Token&) = delete;
    Token(Token&&) = delete;
    ~Token() noexcept;
    int get() const noexcept { return number; }
    static int destroyed() noexcept;
    static Token make(int value);
    Token next(int delta) const;
    int total(const Token& other) const noexcept;
    void transfer(Token& other) noexcept;
    static int same(const Token& left, const Token& right) noexcept;
};
class Stamp {
    explicit Stamp(int value) noexcept : number(value) {}
    int number;
    friend class Factory;
public:
    Stamp(const Stamp&) = delete;
    Stamp(Stamp&&) = delete;
    int get() const noexcept { return number; }
};
class Factory {
public:
    Token token(int value) const;
    Stamp stamp(int value) const noexcept;
};
}
"""

IMPLEMENTATION = """
#include "counter.hpp"
#include <new>
static int finished;
using metrics::Counter;
Counter::Counter(int initial) : values{initial} {
    if (initial < 0) throw initial;
}
Counter::Counter(int first, int second) : values{first, second} {}
Counter::~Counter() noexcept { ++finished; }
int Counter::total() const noexcept {
    int sum = 0;
    for (int value : values) sum += value;
    return sum;
}
void Counter::add(int amount) { values.push_back(amount); }
int Counter::add(double amount) {
    values.push_back(static_cast<int>(amount * 2));
    return total();
}
int Counter::destroyed() noexcept { return finished; }
signed char Counter::repeat(signed char value) const noexcept { return value; }
bool Counter::nonempty() const noexcept { return !values.empty(); }
int Counter::checked(int value) const {
    if (value == 1) throw std::bad_alloc();
    if (value == 2) throw value;
    return total();
}
using metrics::Token;
static int tokens_destroyed;
Token::~Token() noexcept { ++tokens_destroyed; }
int Token::destroyed() noexcept { return tokens_destroyed; }
Token Token::make(int value) {
    if (value < 0) throw value;
    return Token(value);
}
Token Token::next(int delta) const { return Token(number + delta); }
int Token::total(const Token& other) const noexcept { return number + other.number; }
void Token::transfer(Token& other) noexcept {
    other.number += number;
    number = 0;
}
int Token::same(const Token& left, const Token& right) noexcept { return &left == &right; }
Token metrics::Factory::token(int value) const { return Token::make(value); }
metrics::Stamp metrics::Factory::stamp(int value) const noexcept { return Stamp(value); }
"""

PROGRAM = """
import "metrics.wky";

fn Counter make() {
    Counter counter = Counter.create(3, 5);
    counter.add(7);
    println("{counter.add(2.0)}");
    return move(counter);
}

fn main() {
    {
        Counter first = make();
        Counter next = move(first);
        println("{next.total()} {Counter.destroyed()}");
    }
    Counter final = Counter.create(11);
    println("{final.total()} {Counter.destroyed()} {final.repeat((i8)-12)} {final.nonempty()} {final.multiplier()}");
    return 0;
}
"""


def main():
    still = Path(sys.argv[1]).resolve()
    # Clang and Apple Clang can differ on the C++ ABI even when their
    # marketing versions agree, e.g. for immovable small class returns.
    adapter_clang = shutil.which("clang-21") or shutil.which("clang++") or "clang"
    importer = [sys.executable, IMPORTER, "counter.hpp", "--clang", adapter_clang]
    with tempfile.TemporaryDirectory(prefix="still-cpp-classes-") as directory:
        work = Path(directory)
        (work / "counter.hpp").write_text(HEADER)
        (work / "counter.cpp").write_text(IMPLEMENTATION)
        (work / "main.wky").write_text(PROGRAM)
        run([*importer, "--class", "metrics::Counter",
             "--cpp-object", "bindings.o", "-o", "metrics.wky"], work)
        assert b"secret(" not in (work / "metrics.wky").read_bytes()
        run([adapter_clang, "-x", "c++", "-std=c++17", "-O2", "-c", "counter.cpp", "-o", "counter.o"], work)
        run([still, "--check", "main.wky"], work)
        for opt in (0, 2, 3):
            run([still, f"-O{opt}", "main.wky", "--link-c++", "--link-object", "bindings.o",
                 "--link-object", "counter.o", "-o", "counter"], work)
            assert run([work / "counter"], work) == b"19\n19 0\n11 1 -12 true 3\n"
        run([*importer, "--class", "metrics::Counter",
             "--cpp-bitcode", "bindings.bc", "-o", "metrics.wky"], work)
        run([still, "-O3", "main.wky", "--link-c++", "--link-bitcode", "bindings.bc",
             "--link-object", "counter.o", "-o", "bitcode-counter"], work)
        assert run([work / "bitcode-counter"], work) == b"19\n19 0\n11 1 -12 true 3\n"
        (work / "wrong.c").write_text("int mismatch(int input) { return input; }")
        (work / "wrong.wky").write_text("""
extern "c" fn f64 mismatch(f64 input);
fn main() { unsafe { return (i32)mismatch(1.0); } }
""")
        run([adapter_clang, "-emit-llvm", "-c", "wrong.c", "-o", "wrong.bc"], work)
        mismatch = invoke([str(still), "wrong.wky", "--link-bitcode", "wrong.bc"], work)
        assert mismatch.returncode == 1 and b"disagrees with the declaration" in mismatch.stderr, mismatch
        (work / "bad.wky").write_text("""
import "metrics.wky";
fn main() {
    Counter first = Counter.create(2);
    Counter copy = first;
    return copy.total();
}
""")
        result = invoke([str(still), "--check", "bad.wky"], work)
        assert result.returncode == 1 and b"owner" in result.stderr, result
        (work / "readonly.wky").write_text("""
import "metrics.wky";
fn main() {
    Counter value = Counter.create(2);
    release(value.native_object);
    return 0;
}
""")
        private = invoke([str(still), "--check", "readonly.wky"], work)
        assert private.returncode == 1 and b"private" in private.stderr, private
        run([*importer, "--class", "metrics::Counter",
             "--cpp-errors", "result", "--cpp-object", "fallible.o", "-o", "fallible.wky"], work)
        (work / "errors.wky").write_text("""
import "fallible.wky";
fn result<i32, i32> operate() {
    Counter counter = try(Counter.create(13));
    try(counter.add(2));
    i32 good = try(counter.checked(0));
    i32 alloc = match counter.checked(1) { Ok(value) => value, Err(code) => code };
    i32 other = match counter.checked(2) { Ok(value) => value, Err(code) => code };
    println("{good} {alloc} {other}");
    return ok(0);
}
fn main() {
    i32 failed = match Counter.create(-1) { Ok(item) => { release(item); return 99; }, Err(code) => code };
    i32 code = match operate() { Ok(value) => value, Err(error) => error };
    println("{failed} {code}");
    return 0;
}
""")
        for opt in (0, 3):
            run([still, f"-O{opt}", "errors.wky", "--link-c++", "--link-object", "fallible.o",
                 "--link-object", "counter.o", "-o", "errors"], work)
            assert run([work / "errors"], work) == b"15 1 2\n2 0\n"
        run([*importer, "--class", "metrics::Box<int>=IntBox",
             "--class", "metrics::Box<double>=DoubleBox", "--cpp-object", "boxes.o",
             "-o", "boxes.wky"], work)
        (work / "templates.wky").write_text("""
import "boxes.wky";
fn main() {
    IntBox integer = IntBox.create(42);
    DoubleBox real = DoubleBox.create(2.5);
    return integer.get() == 42 && real.get() == 2.5 ? 0 : 1;
}
""")
        run([still, "-O3", "templates.wky", "--link-c++", "--link-object", "boxes.o",
             "-o", "templates"], work)
        assert run([work / "templates"], work) == b""
        (work / "owned.wky").write_text("""
import "owned-bindings.wky";
fn main() {
    Factory factory = Factory.create();
    Stamp stamp = factory.stamp(10);
    if (stamp.get() != 10) { return 5; }
    {
        Ticket blue = factory.token(21);
        Ticket other = blue.next(21);
        Ticket plain = Ticket.make(11);
        if (blue.get() != 21 || other.get() != 42 || plain.get() != 11
            || Ticket.destroyed() != 0) { return 1; }
        unsafe {
            if (plain.total(blue) != 32 || Ticket.same(blue, blue) != 1
                || Ticket.same(blue, other) != 0) { return 3; }
            other.transfer(plain);
        }
        if (other.get() != 0 || plain.get() != 53) { return 4; }
    }
    return Ticket.destroyed() == 3 ? 0 : 2;
}
""")
        for native_flag, link_flag, artifact in (
                ("--cpp-object", "--link-object", "owned.o"),
                ("--cpp-bitcode", "--link-bitcode", "owned.bc")):
            run([*importer, "--class", "metrics::Factory",
                 "--class", "metrics::Token=Ticket", "--class", "metrics::Stamp",
                 native_flag, artifact, "-o", "owned-bindings.wky"], work)
            assert b"pub fn Stamp create(" not in (work / "owned-bindings.wky").read_bytes()
            run([still, "-O3", "owned.wky", "--link-c++", link_flag, artifact,
                 "--link-object", "counter.o", "-o", "owned"], work)
            assert not run([work / "owned"], work)
        no_factory = invoke([*map(str, importer), "--class", "metrics::Stamp",
                             "--cpp-object", "stamp.o", "-o", "stamp.wky"], work)
        assert no_factory.returncode == 1 and b"no supported public constructor or class-producing method" in no_factory.stderr
        assert not (work / "stamp.o").exists() and not (work / "stamp.wky").exists()
        (work / "rejected-borrow.wky").write_text("""
import "owned-bindings.wky";
fn main() {
    Ticket token = Ticket.create(10);
    return token.total(token);
}
""")
        unsafe_call = invoke([str(still), "--check", "rejected-borrow.wky"], work)
        assert unsafe_call.returncode == 1 and b"unsafe" in unsafe_call.stderr, unsafe_call
        (work / "wrong-borrow.wky").write_text("""
import "owned-bindings.wky";
fn main() {
    Ticket token = Ticket.create(10);
    Factory factory = Factory.create();
    unsafe { return token.total(factory); }
}
""")
        wrong_borrow = invoke([str(still), "--check", "wrong-borrow.wky"], work)
        assert wrong_borrow.returncode == 1 and b"declared type" in wrong_borrow.stderr, wrong_borrow
        (work / "leaked-borrow.wky").write_text("""
struct Counter { i32 number; }
fn Counter* leak(@borrow Counter* value) { return value; }
fn main() { return 0; }
""")
        leaked = invoke([str(still), "--check", "leaked-borrow.wky"], work)
        assert leaked.returncode == 1 and b"borrowed receiver or parameter contract failed" in leaked.stderr, leaked
        run([*importer, "--class", "metrics::Token=Ticket", "--cpp-errors", "result",
             "--cpp-object", "owned.o", "-o", "owned-bindings.wky"], work)
        (work / "owned-errors.wky").write_text("""
import "owned-bindings.wky";
fn result<i32, i32> operate() {
    Ticket token = try(Ticket.make(8));
    Ticket second = try(token.next(4));
    unsafe { return second.total(token); }
}
fn main() {
    i32 good = match operate() { Ok(value) => value, Err(code) => -code };
    i32 bad = match Ticket.make(-1) {
        Ok(item) => { release(item); return 99; },
        Err(code) => code
    };
    return good == 20 && bad == 2 ? 0 : 1;
}
""")
        run([still, "-O2", "owned-errors.wky", "--link-c++", "--link-object", "owned.o",
             "--link-object", "counter.o", "-o", "owned-errors"], work)
        assert not run([work / "owned-errors"], work)
        print("C++ construction, overloaded methods, virtual dispatch, move and destruction passed")


if __name__ == "__main__":
    main()
