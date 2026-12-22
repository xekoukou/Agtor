#import "common.typ" : *

#show: init-color-my-agda

=== Structural Complement

There are cases where we do not know the structure of the system we are replacing. We might only
know the context. What structural properties should our system have in order to momentarily interact
with that specific context?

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
module Structural-Complement (Data : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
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

open ΣPred
```
*/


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
