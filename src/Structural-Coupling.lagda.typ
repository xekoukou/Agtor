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
loops. And at each step of the sequence, system `a` will interact with system `b`. It is natural to
assume that it will interact with system `b` at some point.

We see that the type of interaction changes, but that does not really matter. After all, we only
want to make sure that one interaction is certain to happen.

