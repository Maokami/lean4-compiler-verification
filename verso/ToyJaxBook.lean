import ToyJaxBook.Ch01
import ToyJaxBook.Ch02
import ToyJaxBook.Ch03
import ToyJaxBook.Ch04
import ToyJaxBook.Ch05
import ToyJaxBook.Glossary
import ToyJaxBook.Licenses

open Verso.Genre Manual

#doc (Manual) "Lean 4 and Compiler Verification" =>
%%%
authors := ["Jaeho Choi"]
shortTitle := "Lean 4 and Compiler Verification"
tag := "toy-jax"
%%%

A compiler rewrites matrix expressions and translates them into stack instructions. When the rewritten code succeeds, does it hand the same matrix to the next instruction, and when it fails, does it report the same first error? In this book you answer that question with proofs that Lean 4 checks.

The book follows one small tensor language, Toy JAX (two-dimensional integer matrices only), and one expression that grows with it. Part 1 asks what a matrix expression computes. Chapter 1 assigns a value to every expression built from literals, names and transposes, Chapter 2 adds addition and the first error it can raise, and Chapter 3 proves that an optimizer that removes pairs of transposes preserves both values and errors. Part 2 moves the same expressions to a machine. Chapter 4 defines a stack machine and its instruction sequences, and Chapter 5 proves that the generated code returns the source's value or its first error on every initial stack, whatever code follows it. Lean checks every definition, example, expected output and proof in the text when the book is built.

*How to read this book.* Each chapter opens with a question about the previous chapter's language and states what you will be able to prove by its end. Definitions and theorems are numbered and proved in the text, first on paper and then in Lean. Exercises and homework follow the last section, with hints folded under each problem and solutions at the end of the chapter. The homework problems of all five chapters add a scalar multiple to the language one step at a time. Download the [practice files](practice/index.html) to run the starter files and the checker on your own computer. The [glossary](glossary/index.html) gives the Korean equivalents of the technical terms.

We begin in [Chapter 1](chapter-01/index.html) with the expression that transposes an unknown input twice, and ask whether a compiler may remove both transposes before it sees the input.

{include 1 ToyJaxBook.Ch01}

{include 1 ToyJaxBook.Ch02}

{include 1 ToyJaxBook.Ch03}

{include 1 ToyJaxBook.Ch04}

{include 1 ToyJaxBook.Ch05}

{include 1 ToyJaxBook.Glossary}

{include 1 ToyJaxBook.Licenses}
