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
        verify_section3_extensions(still, adapter_clang, work)
        print("C++ construction, overloaded methods, virtual dispatch, move and destruction passed")


EXT_HEADER = """
#pragma once
#include <cstdint>

namespace ext {
struct Counts {
    int ctors;
    int copies;
    int moves;
    int dtors;
};

class Child {
    int value;
public:
    explicit Child(int v) noexcept : value(v) {}
    Child(const Child&) = delete;
    Child(Child&&) = delete;
    ~Child() noexcept;
    int get() const noexcept { return value; }
    void assign(int v) noexcept { value = v; }
    static int destroyed() noexcept;
};

class Owner {
    Child *slot;
public:
    explicit Owner(int initial);
    Owner(const Owner&) = delete;
    Owner(Owner&&) = delete;
    ~Owner() noexcept;
    Child& child_mut() noexcept;
    const Child& child_const() const noexcept;
    Child& item() noexcept;
    const Child& item() const noexcept;
    void reallocate(int next_value);
    static Child& pick(Child& a, Child& b, bool first) noexcept;
};

class MoveArg {
    int value;
public:
    explicit MoveArg(int v) noexcept;
    MoveArg(const MoveArg&) = delete;
    MoveArg(MoveArg&& other) noexcept;
    ~MoveArg() noexcept;
    int get() const noexcept { return value; }
    static int live_ctors() noexcept;
    static int live_copies() noexcept;
    static int live_moves() noexcept;
    static int live_dtors() noexcept;
    static void reset_counts() noexcept;
};

class CopyArg {
    int value;
    bool throw_on_copy;
public:
    explicit CopyArg(int v, bool fail_copy) noexcept;
    CopyArg(const CopyArg& other);
    ~CopyArg() noexcept;
    int get() const noexcept { return value; }
    static int live_ctors() noexcept;
    static int live_copies() noexcept;
    static int live_moves() noexcept;
    static int live_dtors() noexcept;
    static void reset_counts() noexcept;
};

class PrivCopy {
    int value;
    PrivCopy(const PrivCopy& o) noexcept : value(o.value) {}
public:
    explicit PrivCopy(int v) noexcept : value(v) {}
    int get() const noexcept { return value; }
};

class Sink {
public:
    Sink() noexcept = default;
    int consume_move(MoveArg arg) const noexcept;
    int consume_copy(CopyArg arg) const;
    int reject_immovable(Child arg) const noexcept;
    int reject_priv(PrivCopy arg) const noexcept;
};

class Adder {
    int base;
public:
    explicit Adder(int b) noexcept : base(b) {}
    template <typename T>
    T add(T delta) const noexcept { return static_cast<T>(base) + delta; }
};

int compute(int x) noexcept;
int compute(double x) noexcept;
template <typename T>
T triple(T x) noexcept { return x * static_cast<T>(3); }

class Observer {
public:
    virtual ~Observer() = default;
    virtual int on_value(int v) = 0;
};

class WhiskyObserver : public Observer {
    int (*cb)(int, void *);
    void *ctx;
    bool active;
public:
    WhiskyObserver(int (*callback)(int, void *), void *context) noexcept
        : cb(callback), ctx(context), active(callback != nullptr) {}
    ~WhiskyObserver() noexcept override;
    int on_value(int v) override;
    void unregister() noexcept;
    int invoke_via_base(int v) noexcept;
    static int destroyed() noexcept;
};

Child& pick_free(Child& a, Child& b, bool first) noexcept;
}

extern "C" int ext_dispatch_virtual(void *observer_ptr, int value);
extern "C" void ext_unregister_observer(void *observer_ptr);
extern "C" void *ext_make_observer(int (*cb)(int, void *), void *ctx);
extern "C" void ext_destroy_observer(void *observer_ptr);
"""

EXT_IMPL = """
#include "ext.hpp"
#include <stdexcept>

namespace ext {
static int child_dtors = 0;
Child::~Child() noexcept { ++child_dtors; }
int Child::destroyed() noexcept { return child_dtors; }

Owner::Owner(int initial) : slot(new Child(initial)) {}
Owner::~Owner() noexcept { delete slot; }
Child& Owner::child_mut() noexcept { return *slot; }
const Child& Owner::child_const() const noexcept { return *slot; }
Child& Owner::item() noexcept { return *slot; }
const Child& Owner::item() const noexcept { return *slot; }
void Owner::reallocate(int next_value) {
    delete slot;
    slot = new Child(next_value);
}
Child& Owner::pick(Child& a, Child& b, bool first) noexcept { return first ? a : b; }
Child& pick_free(Child& a, Child& b, bool first) noexcept { return first ? a : b; }

static Counts move_counts{};
MoveArg::MoveArg(int v) noexcept : value(v) { ++move_counts.ctors; }
MoveArg::MoveArg(MoveArg&& other) noexcept : value(other.value) {
    other.value = -1;
    ++move_counts.moves;
}
MoveArg::~MoveArg() noexcept { ++move_counts.dtors; }
int MoveArg::live_ctors() noexcept { return move_counts.ctors; }
int MoveArg::live_copies() noexcept { return move_counts.copies; }
int MoveArg::live_moves() noexcept { return move_counts.moves; }
int MoveArg::live_dtors() noexcept { return move_counts.dtors; }
void MoveArg::reset_counts() noexcept { move_counts = {}; }

static Counts copy_counts{};
CopyArg::CopyArg(int v, bool fail_copy) noexcept : value(v), throw_on_copy(fail_copy) {
    ++copy_counts.ctors;
}
CopyArg::CopyArg(const CopyArg& other) : value(other.value), throw_on_copy(other.throw_on_copy) {
    if (other.throw_on_copy) throw std::runtime_error("copy failed");
    ++copy_counts.copies;
}
CopyArg::~CopyArg() noexcept { ++copy_counts.dtors; }
int CopyArg::live_ctors() noexcept { return copy_counts.ctors; }
int CopyArg::live_copies() noexcept { return copy_counts.copies; }
int CopyArg::live_moves() noexcept { return copy_counts.moves; }
int CopyArg::live_dtors() noexcept { return copy_counts.dtors; }
void CopyArg::reset_counts() noexcept { copy_counts = {}; }

int Sink::consume_move(MoveArg arg) const noexcept { return arg.get() + 1; }
int Sink::consume_copy(CopyArg arg) const {
    if (arg.get() < 0) throw std::runtime_error("negative copy arg");
    return arg.get() * 2;
}
int Sink::reject_immovable(Child arg) const noexcept { return arg.get(); }
int Sink::reject_priv(PrivCopy arg) const noexcept { return arg.get(); }

int compute(int x) noexcept { return x + 10; }
int compute(double x) noexcept { return static_cast<int>(x * 4.0); }

static int observer_dtors = 0;
WhiskyObserver::~WhiskyObserver() noexcept { ++observer_dtors; }
int WhiskyObserver::on_value(int v) {
    if (!active || !cb) return -999;
    return cb(v, ctx);
}
void WhiskyObserver::unregister() noexcept { active = false; cb = nullptr; ctx = nullptr; }
int WhiskyObserver::invoke_via_base(int v) noexcept {
    Observer *base = this;
    return base->on_value(v);
}
int WhiskyObserver::destroyed() noexcept { return observer_dtors; }
}

extern "C" int ext_dispatch_virtual(void *observer_ptr, int value) {
    ext::Observer *base = static_cast<ext::WhiskyObserver *>(observer_ptr);
    return base->on_value(value);
}
extern "C" void ext_unregister_observer(void *observer_ptr) {
    static_cast<ext::WhiskyObserver *>(observer_ptr)->unregister();
}
extern "C" void *ext_make_observer(int (*cb)(int, void *), void *ctx) {
    return new ext::WhiskyObserver(cb, ctx);
}
extern "C" void ext_destroy_observer(void *observer_ptr) {
    delete static_cast<ext::WhiskyObserver *>(observer_ptr);
}
"""


def verify_section3_extensions(still, adapter_clang, work):
    import json
    (work / "ext.hpp").write_text(EXT_HEADER)
    (work / "ext.cpp").write_text(EXT_IMPL)
    run([adapter_clang, "-x", "c++", "-std=c++17", "-O2", "-c", "ext.cpp", "-o", "ext.o"], work)
    importer = [
        sys.executable, IMPORTER, "ext.hpp", "--clang", adapter_clang,
        "-D", "WHISKY_TEST_DEFINE=1",
        "--class", "ext::Child",
        "--class", "ext::Owner",
        "--class", "ext::MoveArg",
        "--class", "ext::CopyArg",
        "--class", "ext::PrivCopy",
        "--class", "ext::Sink",
        "--class", "ext::Adder",
        "--cpp-member", "ext::Adder::add<int>=add_int",
        "--cpp-member", "ext::Adder::add<double>=add_double",
        "--cpp-function", "ext::compute",
        "--cpp-function", "ext::triple<int>=triple_int",
        "--cpp-function", "ext::pick_free",
        "--metadata", "ext-meta.json",
    ]
    for native_flag, link_flag, artifact in (
            ("--cpp-object", "--link-object", "ext-bind.o"),
            ("--cpp-bitcode", "--link-bitcode", "ext-bind.bc")):
        run([*importer, native_flag, artifact, "-o", "ext-bindings.wky"], work)
        meta = json.loads((work / "ext-meta.json").read_text())
        assert meta["generator_version"] == "3"
        assert meta["language"] == "c++" and meta["standard"] == "c++17"
        assert meta["target"] and meta["compiler_version"]
        assert "WHISKY_TEST_DEFINE=1" in meta["defines"]
        assert "ext::Adder::add<int>=add_int" in meta["cpp_members"]
        assert "ext::compute" in meta["cpp_functions"]
        text = (work / "ext-bindings.wky").read_text()
        # Deleted/private copy & move operations must remain preserved.
        assert "Omitted ext::Sink::reject_immovable" in text, text
        assert "Omitted ext::Sink::reject_priv" in text, text
        assert "pub fn MoveArg copy(" not in text, text
        assert "pub fn PrivCopy copy(" not in text, text
        assert "pub fn CopyArg copy(" in text, text
        # Const ref wrapper must expose get() and must NOT expose set().
        cref_section = text.split("pub struct ConstChildRef", 1)[1].split("pub struct ", 1)[0]
        assert "fn i32 get(" in cref_section and "assign(" not in cref_section, cref_section

        (work / "ext-main.wky").write_text("""
import "ext-bindings.wky";

extern "c" fn void* ext_make_observer(callback<i32, i32, void*> cb, void* ctx);
extern "c" fn i32 ext_dispatch_virtual(void* obs, i32 val);
extern "c" fn void ext_unregister_observer(void* obs);
extern "c" fn void ext_destroy_observer(void* obs);

@c_abi pub unsafe fn i32 whisky_override_cb(i32 v, void* ctx) {
    i32* acc = (i32*)ctx;
    *acc += v;
    return *acc;
}
i32 g_obs_acc = 10;

fn main() {
    // 1. Mutable and const reference returns + mutation.
    Owner owner = Owner.create(10);
    ChildRef mr = owner.child_mut();
    if (mr.get() != 10) { return 1; }
    mr.assign(42);
    ConstChildRef cr1 = owner.child_const();
    ConstChildRef cr2 = owner.item_const();
    if (cr1.get() != 42 || cr2.get() != 42) { return 2; }

    // 2. Argument-tied reference return stays valid for the live argument.
    Child a = Child.create(100);
    {
        Child b = Child.create(200);
        unsafe {
            ChildRef picked_a = Owner.pick(a, b, true);
            ChildRef picked_free = pick_free(a, b, true);
            picked_a.assign(111);
            if (picked_free.get() != 111) { return 3; }
        }
    }

    // 3. By-value move-only transfer and exact ctor/copy/move/dtor counts.
    MoveArg.reset_counts();
    {
        Sink sink = Sink.create();
        MoveArg m = MoveArg.create(41);
        if (sink.consume_move(move(m)) != 42) { return 4; }
    }
    if (MoveArg.live_ctors() != 1 || MoveArg.live_copies() != 0
        || MoveArg.live_moves() != 1 || MoveArg.live_dtors() != 2) { return 5; }

    // 4. By-value copy-only transfer + explicit copy().
    CopyArg.reset_counts();
    {
        Sink sink = Sink.create();
        CopyArg c = CopyArg.create(21, false);
        CopyArg c2 = c.copy();
        if (sink.consume_copy(move(c2)) != 42 || c.get() != 21) { return 6; }
    }
    if (CopyArg.live_ctors() != 1 || CopyArg.live_copies() != 2
        || CopyArg.live_moves() != 0 || CopyArg.live_dtors() != 3) { return 7; }

    // 5. Free functions, overloads, and concrete template members.
    Adder adder = Adder.create(5);
    if (adder.add_int(7) != 12 || adder.add_double(2.5) != 7.5) { return 8; }
    if (compute(4) != 14 || compute(2.5) != 10 || triple_int(9) != 27) { return 9; }

    // 6. Focused virtual override proof invoking Whisky from C++ virtual dispatch.
    unsafe {
        void* obs = ext_make_observer(&whisky_override_cb, (void*)&g_obs_acc);
        if (ext_dispatch_virtual(obs, 5) != 15) { return 10; }
        if (ext_dispatch_virtual(obs, 7) != 22) { return 11; }
        ext_unregister_observer(obs);
        if (ext_dispatch_virtual(obs, 99) != -999 || g_obs_acc != 22) { return 12; }
        ext_destroy_observer(obs);
    }
    return 0;
}
""")
        run([still, "-O2", "ext-main.wky", "--link-c++", link_flag, artifact,
             "--link-object", "ext.o", "-o", "ext-main"], work)
        assert not run([work / "ext-main"], work), artifact

    # Negative check: calling mutating method on ConstChildRef fails at compile time.
    (work / "ext-const-bad.wky").write_text("""
import "ext-bindings.wky";
fn main() {
    Owner o = Owner.create(1);
    ConstChildRef r = o.child_const();
    r.assign(2);
    return 0;
}
""")
    bad_const = invoke([str(still), "--check", "ext-const-bad.wky"], work)
    assert bad_const.returncode == 1, bad_const

    # Invalidation traps: destruction, owner replacement, native mutating reallocate, and arg-tied stale ref.
    traps = [
        ("destruction", """
import "ext-bindings.wky";
fn ChildRef make_stale() { Owner o = Owner.create(5); return o.child_mut(); }
fn main() { ChildRef r = make_stale(); return r.get(); }
""", b"stale"),
        ("replacement", """
import "ext-bindings.wky";
fn main() {
    Owner o = Owner.create(5);
    ChildRef r = o.child_mut();
    o = Owner.create(9);
    return r.get();
}
""", b"stale"),
        ("mutation", """
import "ext-bindings.wky";
fn main() {
    Owner o = Owner.create(5);
    ConstChildRef r = o.child_const();
    o.reallocate(99);
    return r.get();
}
""", b"stale"),
        ("arg_destroyed", """
import "ext-bindings.wky";
fn ChildRef pick_stale(Child a) {
    Child b = Child.create(20);
    unsafe { return Owner.pick(a, b, false); }
}
fn main() {
    Child a = Child.create(10);
    ChildRef r = pick_stale(move(a));
    return r.get();
}
""", b"stale"),
    ]
    for label, src, diag in traps:
        (work / f"trap-{label}.wky").write_text(src)
        run([still, "-O2", f"trap-{label}.wky", "--link-c++", "--link-object", "ext-bind.o",
             "--link-object", "ext.o", "-o", f"trap-{label}"], work)
        trapped = invoke([str(work / f"trap-{label}")], work)
        assert trapped.returncode != 0 and diag in trapped.stderr, (label, trapped)

    # Exception cleanup during copy-ctor throw and callee throw under --cpp-errors result.
    run([*importer, "--cpp-errors", "result", "--cpp-object", "ext-err.o", "-o", "ext-err.wky"], work)
    (work / "ext-err-main.wky").write_text("""
import "ext-err.wky";
fn result<i32, i32> run_err() {
    Sink sink = try(Sink.create());
    CopyArg bad_copy = try(CopyArg.create(5, true));
    i32 s1 = match bad_copy.copy() { Ok(v) => { release(v); return err(99); }, Err(code) => code };
    CopyArg neg_arg = try(CopyArg.create(-3, false));
    i32 s2 = match sink.consume_copy(move(neg_arg)) { Ok(v) => v, Err(code) => code };
    return ok(s1 == 2 && s2 == 2 ? 0 : 1);
}
fn main() {
    let _reset = CopyArg.reset_counts();
    i32 rc = match run_err() { Ok(v) => v, Err(e) => e };
    if (rc != 0) { return 1; }
    // 2 ctors (bad_copy, neg_arg) + 1 copy (neg_arg moved into consume_copy then copied by C++).
    // bad_copy.copy() threw inside C++ copy ctor; both owned husks must still be destroyed!
    i32 ctors = match CopyArg.live_ctors() { Ok(v) => v, Err(_) => -1 };
    i32 copies = match CopyArg.live_copies() { Ok(v) => v, Err(_) => -1 };
    i32 dtors = match CopyArg.live_dtors() { Ok(v) => v, Err(_) => -1 };
    if (ctors != 2 || copies != 1 || dtors != 3) { return 2; }
    return 0;
}
""")
    run([still, "-O2", "ext-err-main.wky", "--link-c++", "--link-object", "ext-err.o",
         "--link-object", "ext.o", "-o", "ext-err-main"], work)
    assert not run([work / "ext-err-main"], work)


if __name__ == "__main__":
    main()
