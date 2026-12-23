#import "common.typ" : *

#show: init-color-my-agda

= Structural Coupling

We talked in the previous section about the structure of a system `a` and how we can show that it
momentarily interacts with another system `b` . What happens after an interaction?  Well, the
structure changes. Not only that, an interaction could happen inside system `a`, changing its
structure.


/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
open import UF.FunExt

open import PredP
open Pred
open Pred₂
```
*/

```agda
module Structural-Coupling (Data : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
/*
```agda
open import Msg Data Secret
open import Msg-Pred Data Secret
open import &-Structure Data Secret
open import &-Structure-properties Data Secret
open import Structure Data Secret
open import Structure-properties Data Secret
open import Mom-Struct-Coupling Data Secret
open import Structural-Abstraction Data Secret
open import Structural-Complement Data Secret

open ΣPred
```
*/

== Introduction

=== Sequences of Structures and Liveness <seq-liv>

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,-1), [p-3], name: <m1> , fill: msg),
   node((1,-1), [ p-3 ], name: <a1> , fill: actor),
   node((0,0), [ p-5 ], name: <a2> , fill: actor),

   node(enclose: (<m1>, <a1> , <a2>), name: <x1> , align(bottom + right)[a\[1\]],
     fill: bl , layer : -1 ),

   node((1,1.5), [ p-6 ], name: <a-1> , fill: actor),
   node((0,2.5), [ p-5 ], name: <a-2> , fill: actor),

   node(enclose: (<a-1> , <a-2>), name: <x2> , align(bottom + right)[a\[2\]],
     fill: bl , layer : -1 ),


   node((3,0), [ p-1 ], name: <m2> , fill: msg),
   node((4,0), [ p-2 ], name: <a3> , fill: actor),
   node((3,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((3,2), [ p-3 ], name: <a5> , fill: actor),
   node((4,2), [ p-2 ], name: <m3> , fill: msg),

   node(enclose: (<a5>, <m3>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),

   edge-stroke: 0.12em + black.lighten(50%),
   
   edge(<x1> , "->", <x2> , layer : 0 , stroke: 0.17em + olive),
   edge(<m1> , "-->", <a1> , layer : 0),
    ),
 caption: [Evolving structure 1]
) <struct-1>


In the above example,

- we have no way of knowing whether the emitter with predicate `p-3` will choose to interact inside
 its system or outside.

- We have no way of knowing when that interaction will take place, thus we do not know if system `a`
  is at state `a[1]` or `a[2]`.

- At state `a[2]`, we cannot interact, thus it is impossible to prove that the two systems will
  interact.

- Not only that, system `a` could change one more time , or infinitely more times.

#figure(
 diagram(
   spacing:1.5em,
   node-inset: 0.5em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,-1), [p-3], name: <m1> , fill: msg),
   node((1,-1), [ p-3 ], name: <a1> , fill: actor),
   node((0,0), [ p-5 ], name: <a2> , fill: actor),

   node(enclose: (<m1>, <a1> , <a2>), name: <x1> , align(bottom + right)[a\[1\]],
     fill: bl , layer : -1 ),

   node((0,1.5), [ p-2 ], name: <a-3> , fill: actor),
   node((1,1.5), [ p-1 ], name: <a-1> , fill: actor),
   node((0,2.5), [ p-5 ], name: <a-2> , fill: actor),

   node(enclose: (<a-3> , <a-1> , <a-2>), name: <x2> , align(bottom + right)[a\[2\]],
     fill: bl , layer : -1 ),


   node((0,4), [ p-2 ], name: <a--3> , fill: actor),
   node((1,4), [ p-2 ], name: <m--1> , fill: msg),
   node((0,5), [ p-5 ], name: <a--2> , fill: actor),

   node(enclose: (<a--3> , <m--1> , <a--2>), name: <x3> , align(bottom + right)[a\[3\]],
     fill: bl , layer : -1 ),


   node((3,1), [ p-1 ], name: <m2> , fill: msg),
   node((4,1), [ p-2 ], name: <a3> , fill: actor),
   node((3,2), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((4,3), [ p-3 ], name: <a5> , fill: actor),
   node((3,4), [ p-2 ], name: <m3> , fill: msg),

   node(enclose: (<a5>, <m3>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),

   edge-stroke: 0.12em + black.lighten(50%),
   
   edge(<x1> , "->", <x2> , layer : 0 , stroke: 0.16em + olive),
   edge(<x2> , "->", <x3> , layer : 0 , stroke: 0.16em + olive),
   edge(<x3> , (-1 , 4.5) , (-1 , -0.5) , <x1> , "->-" , layer : 0 , stroke: 0.16em + olive),
    ),
 caption: [Evolving structure 2]
) <struct-2>

In @struct-2, things are a little bit different. We have an infinite sequence of structures, that
loops. And at each step of the sequence, system `a` could interact with system `b`. It is natural to
assume that it will interact with system `b` at some point. We see that the type of interaction
changes, but that does not really matter. After all, we only want to make sure that one interaction
is certain to happen.

What does it mean that something will eventually happen? Is it right to do so? Well , we have
already talked that interactions happen at random. We could say that each interaction has a non-zero
probability of happening. Even if that probability is very small, if you are able to make that
interaction an infinite amount of times, the probability of doing the interaction once is certain.

Which means that even if only `a[2+3n]` interacted with system `b` , then that interaction would
take place because we have that possibility an infinite number of times.

#axiom[Liveness][If an interaction is possible to happen an infinite number of times, it will happen
 eventually.]

Let us look again at @struct-2. There is something strange happening here. Our diagram shows the
infinite sequence of structures that `a` goes through, due to interactions between its elements.
This contradicts the liveness property we just described. Thus this sequence of structures is not
possible for system `a`. System `a` will interact at some point with system `b`, and thus
invalidate our diagram.

And here's something very interesting. System `a` , when left alone, creates its own conditions for
interacting with another system. Only *a posteriori* can we say that this cannot happen, because the
conditions for the liveness property are met.

Liveness guarantees *progress* by a posteriori removing the sequences that have no interaction with
another system.

We will omit the formal specification of *liveness* until we have further developed our theory.


=== Domain of Interactivity


#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,


   node((0,0), [ p-1 ], name: <m2> , fill: msg),
   node((1,0), [ p-2 ], name: <a3> , fill: actor),
   node((0,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((0,3), [ p-4 ], name: <a5> , fill: actor),
   node((1,2), [ p-5 ], name: <m3> , fill: msg),
   node((0,2), [ p-6 ], name: <m4> , fill: msg),

   node(enclose: (<a5>, <m3> , <m4>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),


   node((3,1), [ p-1 ∨ p-5], name: <m12> , fill: msg),
   node((4,0), [ p-4 ∧ p-2], name: <a13> , fill: actor),

   node(enclose: (<m12>, <a13>), name: <c4> , align(bottom + right)[W],
     fill: bl, layer : -1 ),

   node((3,3), [ p-4 ∧ p-3 ], name: <a15> , fill: actor),
   node((4,2), [ p-6 ∨ p-1 ], name: <m13> , fill: msg),

   node(enclose: (<a15>, <m13>), name: <c3> , align(bottom + right)[Q],
     fill: ye, layer : -1 ),



   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m2> , "o-o", <m12> , bend: -20% , layer : 0 ,stroke: red),
   edge(<a3> , "o-o", <a13> , layer : 0 ,stroke: red),

   edge(<a5> , "o-o", <a13> , bend: -20% , layer : 0 ,stroke: red),
   edge(<m3> , "o-o", <m12> , layer : 0 ,stroke: red),

   edge(<m2> , "o-o", <m13> , bend: -20% , layer : 0 ,stroke: red),
   edge(<a4> , "o-o", <a15> , bend: +20% , layer : 0 ,stroke: red),

   edge(<a5> , "o-o", <a15> , bend: -20% , layer : 0 ,stroke: red),
   edge(<m4> , "o-o", <m13> , bend: -20% , layer : 0 ,stroke: red),

 ),
 caption: [Subtyping as a partial order]
) <dom-1>

At @str-abs, we introduced a partial order on the structure of systems as a way of abstraction. On
@dom-1 , we see that system `a ≼ W` and `a ≼ Q`. What do we notice from this example?

- A system can have multiple structural astractions with entirely different characteristics,
 depending on the things that we want to abstract.

- If we assume that the structure on the left is the actual structure of the system, then if we
  described our system as `W`, we wouldn't know that it could possibly interact with `p-3` msgs if
  it was in case 1, or that it could emitt a `p-6` msg if it was in case 2.

Isn't that the point of abstraction, you might say? Well the point of abstraction is to hide the
structure of the system. But if an interaction does happen, that is not expressed in the Struct type,
then we will get a new structure due to that interaction. As interactions happen, we get a sequence
of structures. So even though we can abstract the structure of the system, we can't hide the fact
that the system will change if an interaction happens. Thus we need to describe the domain of
interactions of a system, and of-course the new structure that will emerge.

#box-theory[

A Domain of Interaction describes all the improbable but possible types of interaction of a system
while the structure of a system helps us prove that an interaction will happen at some point, no
matter what.

]

Given that our systems are open systems and we do not have a complete knowledge of the environment,
we need to model all interactions with the environment even if we can't prove that they will
happen. If one looks at @seq-liv again , she can see that the more we know about the environment of
a system, the more we can precisely describe the possible states of the system, removing cases that
are not posible.

#box-theory[

Composition of systems does decrease their individual degrees of freedom.

]
