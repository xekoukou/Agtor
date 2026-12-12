#import "common.typ": *

#show: init-color-my-agda


=== *&*-Structure of `MTypes`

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
module &-Structure (Msg : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
]

/*
```agda
open import Msg-Pred Msg Secret
open import Msg-Pred-properties Msg Secret
```
*/

#box-code()[
```agda
_₂ : (MType 𝓥) × 𝟚 → 𝟚
(bs , ₂) ₂ = ₂

_＝₂_ : ∀ {𝓥} → (x y : MType 𝓥 × 𝟚) → 𝓤 ⊔ 𝓥 ̇
x ＝₂ y = (x ₂ ＝ y ₂) × (< < y > > ⇔ₚ < < x > >)


<&PSet> : ∀ 𝓥 𝓦 → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⁺ ̇
<&PSet> 𝓥 𝓦 = (MType 𝓥 × 𝟚) Pred 𝓦 

C&p : ∀ 𝓥 𝓦 → (<&PSet> 𝓥 𝓦) Pred (𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦)
C&p 𝓥 𝓦 P = 𝟙

&PSet : ∀ 𝓥 𝓦 → 𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦 ⁺ ̇
&PSet 𝓥 𝓦 = Σ (C&p 𝓥 𝓦)

module &ΣPred₂ {𝓥} {𝓦} = ΣPred₂ {C = C&p 𝓥 𝓦} (λ s e → cons-is-non-empty) (λ s e → cons-is-non-empty)

open &ΣPred₂ public
```
]
