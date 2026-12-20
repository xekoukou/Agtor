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


=== Structural Abstraction

We have now defined the condition for two systems to be momentarily coupled. We saw that this
depends on the structure of those systems. This is problematic, because any change inside one of the
systems might break coupling. What we want is to provide the minimum details about the internal
structure of the system, that at the same time guarantee interaction, so as to allow their separate
independent evolution as we described in @compLev .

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

=== Structural Complement

There are cases where we do not know the structure of the system we are replacing. We might only
know the context. What structural properties should our system have in order to momentarily interact
with that specific context?

We know from the previous section that if `a ≼ b` and `b` is coupled with `c`, then `a` is coupled
with `c`. Thus, all we need to find is the greatest `b` that is coupled with `c`. It shouldn't have
any elements that do not contribute in the interaction with c, and the elements that it has should
impose the least amount of _constrain_ on the structure.

The best way to illustrate the construction of such a structure is with an example.

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

/*
   node((0,1), [(p-2 or p-3) and p-4], name: <m1> , fill: msg),
   node((1,1), [ p-2 ], name: <a1> , fill: actor),
   node((0,2), [ p-3 ], name: <a2> , fill: actor),

   node(enclose: (<m1>, <a1> , <a2>),
     fill: bl , layer : -1 ),
*/

   node((2,0), [ p-1 ], name: <m2> , fill: msg),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((2,2), [ p-3 ], name: <a5> , fill: actor),
   node((3,2), [ p-2 ], name: <m3> , fill: msg),

   node(enclose: (<a5>, <m3>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),
/*
   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "-->", <a3> , bend: 20% , layer : 0),
   edge(<m1> , "-->", <a4> , bend: -20% , layer : 0),
   edge(<m3> , "-->", <a1> , bend: 20% , layer : 0),
*/
    ),
 caption: [Example on complement construction]
) <compl-1>

First of all, we need our structure  `strᶜ` to be interactive on both cases of `str`.

- For case 2, we could pick that we want to interact with emitter p-2. Thus we want to introduce a
  reactor `p-2`. Anything smaller that `p-2` cannot guarantee interaction, anything bigger and it
  introduces unnecessary contraints on the reactor, it needs to interact to messages bigger that `p-2`
  which is not necessary.

- For case 1, we want to interact with reactor `p-2`. Thus an emitter `p-2` would suffice. But if
  you look at case 1, there is also the reactor `p-3`, which means that an emitter `p-3 or p-2`
  would also interact with case 1. Since we want to impose the least amount of restrictions on the structure, we introduce this more general emitter.

#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,1), [p-2 or p-3], name: <m1> , fill: msg),
   node((0,2), [ p-2 ], name: <a1> , fill: actor),

   node(enclose: (<m1>, <a1>),
     fill: bl , layer : -1 ),

   node((2,0), [ p-1 ], name: <m2> , fill: msg),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((2,2), [ p-3 ], name: <a5> , fill: actor),
   node((3,2), [ p-2 ], name: <m3> , fill: msg),

   node(enclose: (<a5>, <m3>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "-->", <a3> , bend: 20% , layer : 0),
   edge(<m1> , "-->", <a4> , bend: -20% , layer : 0),
   edge(<m3> , "-->", <a1> , bend: 20% , layer : 0),

    ),
 caption: [Example on complement construction]
) <compl-2>

Looking at our solution, we see that we have randomly selected some elements from each case, and turned
them into their opposites. But any selection would suffice. Thus our construction is still
constraining the structure more than necessary.



#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((-1,-1), [p-1], name: <a11> , fill: actor),
   node((-1,0), [ p-3 ], name: <m11> , fill: msg),

   node(enclose: (<a11>, <m11>), name: <z1> ,
     fill: bl , layer : -1 ),

   node((0,-1), [p-1], name: <a15> , fill: actor),
   node((0,0), [ p-2 ], name: <a16> , fill: actor),

   node(enclose: (<a15>, <a16>), name: <z2> ,
     fill: bl , layer : -1 ),


   node((0,1), [p-2 or p-3], name: <m12> , fill: msg),
   node((0,2), [ p-3 ], name: <m13> , fill: msg),

   node(enclose: (<m12>, <m13>), name: <z3> ,
     fill: bl , layer : -1 ),


   node((0,3), [p-2 or p-3], name: <m1> , fill: msg),
   node((0,4), [ p-2 ], name: <a1> , fill: actor),

   node(enclose: (<m1>, <a1>), name: <z4> ,
     fill: bl , layer : -1 ),

   node(enclose: (<z1>, <z2>, <z3> , <z4>),
     layer : -1 , stroke: dotted),


   node((2,0), [ p-1 ], name: <m2> , fill: msg),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((2,2), [ p-3 ], name: <a5> , fill: actor),
   node((3,2), [ p-2 ], name: <m3> , fill: msg),

   node(enclose: (<a5>, <m3>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "-->", <a3> , bend: 20% , layer : 0),
   edge(<m1> , "-->", <a4> , bend: -20% , layer : 0),
   edge(<m3> , "-->", <a1> , bend: 20% , layer : 0),

   edge(<a15> , "<--", <m2> , bend: 20% , layer : 0),
   edge(<a16> , "<--", <m3> , bend: 20% , layer : 0),

   edge(<a11> , "<--", <m2> , layer : 0),
   edge(<m11> , "-->", <a5> , bend: 20% , layer : 0),

   edge(<m12> , "-->", <a3> , layer : 0),
   edge(<m12> , "-->", <a4> , layer : 0),
   edge(<m13> , "-->", <a5> , layer : 0),

    ),
 caption: [Example on complement construction]
) <compl-2>


This is the most general structure we could construct. For example:


#figure(
 diagram(
   spacing:2.3em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((-3,0), [p-1 or p-2 or p-12], name: <a35> , fill: actor),
   node(enclose: (<a35>), name: <d1> ,
     fill: ye , layer : -1 ),

   node((-3,1), [ p-3 and p-9], name: <m33> , fill: msg),
   node(enclose: (<m33>), name: <d2> ,
     fill: ye , layer : -1 ),

   node(enclose: (<d1>, <d2>), align(bottom + right)[Q] ,
     layer : -1 , stroke: dotted),


   node((-1,-1), [p-1], name: <a11> , fill: actor),
   node((-1,0), [ p-3 ], name: <m11> , fill: msg),

   node(enclose: (<a11>, <m11>), name: <z1> ,
     fill: bl , layer : -1 ),

   node((0,-1), [p-1], name: <a15> , fill: actor),
   node((0,0), [ p-2 ], name: <a16> , fill: actor),

   node(enclose: (<a15>, <a16>), name: <z2> ,
     fill: bl , layer : -1 ),


   node((0,1), [p-2 or p-3], name: <m12> , fill: msg),
   node((0,2), [ p-3 ], name: <m13> , fill: msg),

   node(enclose: (<m12>, <m13>), name: <z3> ,
     fill: bl , layer : -1 ),


   node((0,3), [p-2 or p-3], name: <m1> , fill: msg),
   node((0,4), [ p-2 ], name: <a1> , fill: actor),

   node(enclose: (<m1>, <a1>), name: <z4> ,
     fill: bl , layer : -1 ),

   node(enclose: (<z1>, <z2>, <z3> , <z4>),
     layer : -1 , stroke: dotted),


   node((2,0), [ p-1 ], name: <m2> , fill: msg),
   node((3,0), [ p-2 ], name: <a3> , fill: actor),
   node((2,1), [ p-3 ], name: <a4> , fill: actor),

   node(enclose: (<m2>, <a4>, <a3>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((2,2), [ p-3 ], name: <a5> , fill: actor),
   node((3,2), [ p-2 ], name: <m3> , fill: msg),

   node(enclose: (<a5>, <m3>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),

   edge-stroke: 0.12em + black.lighten(50%),

   edge(<m1> , "-->", <a3> , bend: 20% , layer : 0),
   edge(<m1> , "-->", <a4> , bend: -20% , layer : 0),
   edge(<m3> , "-->", <a1> , bend: 20% , layer : 0),

   edge(<a15> , "<--", <m2> , bend: 20% , layer : 0),
   edge(<a16> , "<--", <m3> , bend: 20% , layer : 0),

   edge(<a11> , "<--", <m2> , layer : 0),
   edge(<m11> , "-->", <a5> , bend: 20% , layer : 0),

   edge(<m12> , "-->", <a3> , layer : 0),
   edge(<m12> , "-->", <a4> , layer : 0),
   edge(<m13> , "-->", <a5> , layer : 0),

   edge(<a35> , "o-o", <a15> , layer : 0 ,stroke: 0.12em + red),
   edge(<a35> , "o-o", <a16> , bend: -20% , layer : 0 ,stroke: 0.12em + red),
   edge(<m33> , "o-o", <m13> , layer : 0 ,stroke: 0.12em + red),
   edge(<m33> , "o-o", <m12> , layer : 0 ,stroke: 0.12em + red),

    ),
 caption: [Example on complement construction]
) <compl-3>

As you can see from @compl-3, structure `Q` can pick any of the &-structures of `strᶜ` to be less
than`(≼&)` for each of its &-structures. This is due to the definition of partial order `≼` on
structures.


Let us now describe how we construct the structural complement of `a`, now named `a ᵀ`.

1. We merge all reactors into one for each &-structure.

#box-code()[

```agda
&-⋁r∈_ : &-Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) → &-Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺)
&-⋁r∈_ &pa
 = (λ { (v , is-reacting) → < v > ⇔ₚ < ⋁r∈ &pa >
      ; (v , is-emitting) → < &pa > (v , is-emitting)}) , ⋆


s⋁r∈_ : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺) → Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)
s⋁r∈_ a = (λ &v → Σ &a ꞉ Σ < a > , < &v > ⇔ₚ < &-⋁r∈ < &a > >) , ⋆

```
]

We reverse the polarity of the elements, an emitter becomes a reactor, and a reactor an emitter.


#box-code()[

```agda

_ᶜ : EType 𝓥 → EType 𝓥
(a , is-reacting) ᶜ = a , is-emitting
(a , is-emitting) ᶜ = a , is-reacting

```

]

We pick one element from each &-structure.

#box-code()[

```agda

Fun : Struct 𝓥 𝓦 𝓣 → _ ̇
Fun {𝓥 = 𝓥} {𝓦 = 𝓦} a
 = (&a : Σ < a >) → Σ < < &a > >

```

]

And we construct a new &-structure out of this selection.

#box-code()[

```agda
F⇒&P : {a : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)} → Fun a
        → &-Struct 𝓥 (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)
F⇒&P {a = a} f = (λ o → Σ &a ꞉ Σ < a > , < f &a > ＝ₑₗ (o ᶜ)) , ⋆
```

]

Finally, we construct a new structure by taking all &-structures from any possible selection of
elements.

#box-code()[

```agda
_ᵀ : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺) → Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)
(a ᵀ) =  (λ o → let ⋁ra = s⋁r∈ a
                in Σ f ꞉ Fun ⋁ra , < F⇒&P f > ⇔ₚ < o >) , ⋆
```

]

#proposition[ A structure `a` interacts with its complement `aᵀ`.
]

#box-ref-code()[

```
a-interacts-with-aᵀ : (a : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → One-interaction-is-possible a (a ᵀ)
```

]

#proposition[ Any structure `b` that interacts with `a` is less that `aᵀ`, `b ≼ aᵀ`.
]

#box-ref-code()[

```

Rem-impr-⋁r∈ : (a : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) 𝓣) → 𝓤 ⁺ ⊔ 𝓥 ⁺⁺ ⊔ 𝓣 ̇
Rem-impr-⋁r∈ {𝓥 = 𝓥} a = ∀ (&a : Σ < a >) → Σ v ꞉ MType 𝓥 , < v > ⇔ₚ < ⋁r∈ < &a > >

Rem-impr-F⇒&P : (a : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → _
Rem-impr-F⇒&P {𝓥 = 𝓥} a = (f : Fun a) → Σ p ꞉ &-Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) , < F⇒&P f > ⇔ₚ < p >

cb-red⇒c≼bᵀ : (a b : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → Rem-impr-⋁r∈ a → Rem-impr-F⇒&P (s⋁r∈ a) → One-interaction-is-possible a b → b ≼ (a ᵀ)

```

]


The proofs can be found in @mom-proofs.
