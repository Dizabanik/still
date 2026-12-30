# Which buffer does the result borrow?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

A function takes two buffers and hands one back to the caller.
Can the caller overwrite the second buffer while using the result?
Try checking this definition.

<!-- reject: MIR error [6] -->
```wky
fn []u8 pick([]u8 first, []u8 second) {
    return first;
}
```

From the body we can see it's safe to overwrite `second`. A caller in
another file has only the signature to go on. Still needs us to say
which buffer backs the result.

## Returning a view

```wky
fn []u8 pick([]u8 first, []u8 second) from(first) {
    return first;
}

fn []u8 choose(bool left, []u8 first, []u8 second) from(first, second) {
    if (left) { return first; }
    return second;
}
```

In `pick`, try returning `second`. Still checks the promise against
the body. In `choose` the caller keeps **both** inputs alive while the
result is in use, even though only one was returned. If this gets in
the way, move the branch to the caller and borrow only what you need
in each arm.

With just one eligible input Still can often infer the origin.
Writing it down is still useful in a public interface.

What if we want to let the caller edit the result? A
[writable view](mutable-views.md) keeps the same connection to its
source, and also gives the caller exclusive access.

## What if the function returns nothing?

A lexer might append tokens to a vector we've already allocated.
Each token contains a slice of the source file. Where would we put
`from` in a function returning `void`?

Use `wky check --contracts tokens.wky` for these two examples.
This lets us examine the borrow separately from the possibility
that `vec_push` runs out of memory.

```wky
view struct Token {
    []u8 spelling;
}

fn void add_word([]u8 text, mut vec<Token> words) holds(words <- text) {
    vec_push(words, Token { spelling: read_view(text) });
}
```

Read the arrow towards the place we put the view. `words` now holds a
borrow of `text`. You can also write `mut vec<Token> words holds(text)`
inside the parameter list. Remove the clause and the body no longer
meets its signature.

It doesn't matter that the vector owns its entries. It owns the slices,
and the slices still need the bytes. Here's what that means at a call.

<!-- reject: MIR error [5] -->
```wky
view struct Token { []u8 spelling; }

fn void add_word([]u8 text, mut vec<Token> words) holds(words <- text) {
    vec_push(words, Token { spelling: read_view(text) });
}

pub fn i32 main() {
    vec<Token> words = vec_new();
    {
        [2]u8 word = {104, 105};
        add_word(word, mut words);
    }
    println("{words[0].spelling}");
    return 0;
}
```

Move the declaration of `word` outside the inner block, or finish
printing before you leave it. For a lexer that keeps tokens from many
files, keeping the complete source files around is often quite reasonable.
Another representation is a file identifier and two offsets. In that case
**you** have to look up the right file and check the range when reading it.

[How Still follows these dependencies](../compiler/mir.md) · [Pitfalls](pitfalls.md)
