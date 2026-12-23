#import "common.typ" : *

#show: init-color-my-agda

=== Structural Abstraction <str-abs>

We have now defined the condition for two systems to be momentarily coupled. We saw that this
depends on the structure of those systems. This is problematic, because any change inside one of the
systems might break coupling. What we want is to provide the minimum details about the internal
structure of the system, that at the same time guarantee interaction, so as to allow their separate
independent evolution as we described in @compLev .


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
module Structural-Abstraction (Data : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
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

open ΣPred
```
*/

Let us first define a `Substitution rule`:
#definition[

A system `a` can substitute a system `b`, if for any contex `ctx`, if `b` , `ctx` are coupled, then
`a` , `ctx` are coupled.

]

#box-code()[
```agda
_⊑&_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → 𝓤ω 
pa ⊑& pb = ∀{𝓥' 𝓦'} → (ctx : &-Struct 𝓥' 𝓦')
   → &-One-interaction-is-possible pb ctx → &-One-interaction-is-possible pa ctx

_⊑_ : Struct 𝓥 𝓦 𝓣 → Struct 𝓥' 𝓦' 𝓣' → 𝓤ω 
pa ⊑ pb = ∀{𝓥' 𝓦' 𝓣'} → (ctx : Struct 𝓥' 𝓦' 𝓣')
   → One-interaction-is-possible pb ctx → One-interaction-is-possible pa ctx
```
]

Now that we have defined our goal, we need to find a relation between systems `a` and `b` that makes
`a` a substitute of `b`.  We do this by defining a partial order on structures.

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [ p-3 and p-4 ], name: <m1> , fill: msg),
   node((1,0), [... ], name: <a1> , fill: actor),
   node((0,1), [ ... ], name: <a2> , fill: actor),

   node(enclose: (<m1>, <a1> , <a2>),
     fill: bl , layer : -1 ),


   node((2,0), [ p-3 ], name: <m2> , fill: msg),
   node((3,0), [ ... ], name: <a3> , fill: actor),
   node((2,1), [ ... ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1>,
     fill: gr, layer : -1 ),

   node((4,0), [ p-2 ], name: <a5> , fill: actor),
   node((5,0), [ p-1 ], name: <a6> , fill: actor),
   node((4,1), [ ... ], name: <m4> , fill: msg),

   node(enclose: (<a5>, <a6> , <m4>), name: <c2>,
     fill: ye, layer : -1 ),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "o-o", <m2> , bend: 20% , layer : 0 ,stroke: 0.12em + red),
   edge(<m1> , "-->", <a5> , bend: 20% , layer : 0 , stroke: 0.12em + red.lighten(50%)),
   edge(<m1> , "-->", <a6> , bend: -20% , layer : 0 , stroke: 0.12em + red.lighten(50%)),
   edge(<m2> , "-->", <a5> , bend: 20% , layer : 0),
   edge(<m2> , "-->", <a6> , bend: -20% , layer : 0),
    ),
 caption: [example for @pr1]
) <mom-2>



#proposition[
if for an emitter `em-b` of &-structure `b`, `a` has a smaller emitter `em-a` , then if
the emitter `em-b` is guaranteed to interact with the `ctx`, so does `em-a`.
] <pr1>

Because of this, we define:

#box-code()[
```agda
∀-emitter-in_∃-a-smaller-in_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → _
∀-emitter-in &b ∃-a-smaller-in &a = (bem : emitter-in &b) → Σ aem ꞉ emitter-in &a , < < aem > > ⇒ₚ < < bem > >
```
]

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [ p-3 ], name: <a10> , fill: actor),
   node((1,0), [ p-2 ], name: <a1> , fill: actor),
   node((0,1), [ p-4 or p-5 ], name: <a9> , fill: actor),

   node(enclose: (<a10>, <a1> , <a9>),
     fill: bl , layer : -1 ),


   node((2,0), [ ... ], name: <a2> , fill: actor),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 or p-4 ], name: <a4> , fill: actor),

   node(enclose: (<a2>, <a4>, <a3>), name: <c1>,
     fill: gr, layer : -1 ),

   node((4,0), [ ... ], name: <a5> , fill: actor),
   node((5,0), [ ... ], name: <a6> , fill: actor),
   node((4,1), [ P-5 ], name: <m4> , fill: msg),

   node(enclose: (<a5>, <a6> , <m4>), name: <c2>,
     fill: ye, layer : -1 ),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<a1> , "o-o", <a3> , bend: 20% , layer : 0 ,stroke: 0.12em + red),
   edge(<a9> , "o-o", <a4> , bend: 10% , layer : 0 ,stroke: 0.12em + red),
   edge(<a10> , "o-o", <a4> , bend: 10% , layer : 0 ,stroke: 0.12em + red),
   edge(<a10> , "<--", <m4> , layer : 0 ,stroke: 0.12em + red.lighten(50%)),
   edge(<a9> , "<--", <m4> , bend: 10% , layer : 0 ,stroke: 0.12em + red.lighten(50%)),
   edge(<a1> , "<--", <m4> , bend: 10% , layer : 0 ,stroke: 0.12em + red.lighten(50%)),
   edge(<a3> , "<--", <m4> , bend: 10% , layer : 0),
   edge(<a4> , "<--", <m4> , bend: 10% , layer : 0),
    ),
 caption: [example for @pr2]
) <mom-3>

#proposition[

if for every reactor `re-b` of &-structure `b` , `re-b` is covered by the reactors of `a`, then if an
emitter of the context is covered by the reactors of `re-b` , it will also be covered by the reactors
of `a`.

] <pr2>

#box-code()[
```agda

∀-reactor-in_∃-covering-in_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → _
∀-reactor-in &b ∃-covering-in &a
 = (bre : reactor-in &b) → < bre > has-covering-at &a

```
]

#definition[

If both conditions of @pr1 and @pr2 hold, then we say that `a ≼& b` , a is less than b.

]

#proposition[

If `a ≼& b` , then a can substitute b, `a ⊑& b`.

]

#box-code()[
```agda

infix 2 _≼&_
_≼&_ : &-Struct 𝓥 𝓦 → &-Struct 𝓥' 𝓦' → _
&a ≼& &b = ∀-emitter-in &b ∃-a-smaller-in &a × (∀-reactor-in &b ∃-covering-in &a)

```
]

#definition[

If for every `&a` in `a` ,there is a `&b` in `b` such that `a ≼& b`, then we say that `a ≼ b` , `a` is
less than `b`.

]

#proposition[

If `a ≼ b` , then a can substitute b, `a ⊑ b`.

]

#box-code()[
```agda

infix 2 _≼_
_≼_ : Struct 𝓥 𝓦 𝓣 → Struct 𝓥' 𝓦' 𝓣' → _
a ≼ b = (&a : Σ < a >) → Σ &b ꞉ Σ < b >  , < &a > ≼& < &b >

```
]

#box-ref-code()[
```
≼&→⊑& : (&a : &-Struct 𝓥 𝓦) → (&b : &-Struct 𝓥' 𝓦') → &a ≼& &b → &a ⊑& &b

≼→⊑ : (a : Struct 𝓥 𝓦 𝓣) → (b : Struct 𝓥' 𝓦' 𝓣') → a ≼ b → a ⊑ b
```
]

The proofs can be found in @mom-proofs.
