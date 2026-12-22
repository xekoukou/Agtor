#import "common.typ" : *

#show: init-color-my-agda

== Momentary Structural Coupling

Now that we have laid down our definitions, we are ready to discuss when two systems `A` and `B`
structurally guarantee that a communication step is possible at a specific moment in time.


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
module Mom-Struct-Coupling (Data : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
/*
```agda
open import Msg Data Secret
open import Msg-Pred Data Secret
open import &-Structure Data Secret
open import &-Structure-properties Data Secret
open import Structure Data Secret
open import Structure-properties Data Secret

open ΣPred
```
*/

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,1), [(p-2 or p-3) and p-4], name: <m1> , fill: msg),
   node((1,1), [ p-2 ], name: <a1> , fill: actor),
   node((0,2), [ p-3 ], name: <a2> , fill: actor),

   node(enclose: (<m1>, <a1> , <a2>),
     fill: bl , layer : -1 ),


   node((2,0), [ p-1 ], name: <m2> , fill: msg),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((2,2), [ p-3 ], name: <a5> , fill: actor),
   node((3,2), [ p-2 ], name: <m3> , fill: msg),
   node((2,3), [ p-1 ], name: <m4> , fill: msg),

   node(enclose: (<a5>, <m3> , <m4>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "-->", <a3> , bend: 20% , layer : 0),
   edge(<m1> , "-->", <a4> , bend: -20% , layer : 0),
   edge(<m3> , "-->", <a1> , bend: 20% , layer : 0),

    ),
 caption: [One interaction is possible in any of the two cases.]
) <mom-1>


As we we saw in @three-villages-2 , for a specific `&-Structure`, all we need is that an emitter is
guaranteed to be accepted by any of the reactors of the other system. Thus, we need a covering of
the predicate of an emitter by the reactors of the other system. The union (`⋁r∈`) of all reactors
is the maximum covering that we can build, thus this will be our condition.

#box-code()[
```agda
-- TODO It should be non-empty.
_has-covering-at_ : MType 𝓥 → &-Struct 𝓥' 𝓦 → _ ̇
_has-covering-at_ b &p
 = < b > ⇒ₚ < ⋁r∈ &p >

∃-emitter-at_covered-by_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⊔ 𝓥' ⁺ ⊔ 𝓦' ̇
∃-emitter-at a covered-by b = Σ em ꞉ emitter-in a , (< em > has-covering-at b) 
```
]

Of course, the other direction is also acceptable. Thus :

#box-code()[
```agda

&-One-interaction-is-possible : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⊔ 𝓥' ⁺ ⊔ 𝓦' ̇
&-One-interaction-is-possible a b = ∃-emitter-at a covered-by b + ∃-emitter-at b covered-by a

```
]

But a system can be in any number of `&-Structures` without us being able to figure out a priori
where it is. Thus we need to guarantee that an interaction is possible at any combination of
`&-Structures` of systems `a` and `b`.

#box-code()[
```agda

One-interaction-is-possible : Struct 𝓥 𝓦 𝓣 → Struct 𝓥' 𝓦' 𝓣' → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⁺ ⊔ 𝓥' ⁺ ⊔ 𝓦' ⁺ ⊔ 𝓣 ⊔ 𝓣' ̇
One-interaction-is-possible a b
 = (&a : Σ < a >) → (&b : Σ < b > ) → &-One-interaction-is-possible < &a > < &b >

```
]
