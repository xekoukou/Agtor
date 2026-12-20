#import "common.typ": *

#show: init-color-my-agda


=== Structure

/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
open import MLTT.List
open import UF.Subsingletons

open import PredP
open Pred
open Pred₂
open ΣPred
open import Lists
```
*/

#box-code()[
```agda
module Structure (Msg : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
]

/*
```agda
open import Msg-Pred Msg Secret
open import Msg-Pred-properties Msg Secret
open import &-Structure Msg Secret
```
*/

#figure(
 diagram(
   spacing:2em,
   node-inset: 0.7em,     // padding around node body
   node-corner-radius: 0.7em,
   node-shape: rect,

   node((0,0), [ e-1 ], name: <pos-fish> , fill: msg),
   node((1,0), [ r-2 ], name: <pos-wood> , fill: actor),
   node((0,1), [ r-3 ], name: <pos-potatoes> , fill: actor),

   node(enclose: (<pos-fish>, <pos-potatoes>, <pos-wood>), name: <c1> , align(bottom + right)[case 1],
     fill: gr, layer : -1 ),

   node((2,0), [ r-3 ], name: <ou-fish> , fill: actor),
   node((3,0), [ e-2 ], name: <ou-wood> , fill: msg),
   node((2,1), [ e-1 ], name: <ou-cherries> , fill: msg),

   node(enclose: (<ou-fish>, <ou-wood> , <ou-cherries>), name: <c2> , align(bottom + right)[case 2],
     fill: gr, layer : -1 ),

   node(enclose: (<c1>, <c2>),
     layer : -1 , stroke: dotted),
    ),
 caption: [A Structure with 2 possible states]
) <str-1>


The general structure is a bit more interesting. There are cases where we do not know the `&-Struct` of a system, the only thing we can do is describe the possible cases our system could enter into. The choice of the `&-Struct` of the system is external, due to environmental factors thar are beyond our control. We will name this as `Struct`.

#box-code()[
```agda

Struct-has-prop : ∀ 𝓥 𝓦 𝓣 → ((&-Struct 𝓥 𝓦) Pred 𝓣) Pred (𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⊔ 𝓣)
Struct-has-prop 𝓥 𝓦 𝓣 P = 𝟙

Struct : ∀ 𝓥 𝓦 𝓣 → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⁺ ⊔ (𝓣 ⁺) ̇
Struct 𝓥 𝓦 𝓣 = Σ (Struct-has-prop 𝓥 𝓦 𝓣)

```
]
