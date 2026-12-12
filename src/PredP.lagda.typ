#import "common.typ": *

#show: init-color-my-agda

= Predicates <predicates>

/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan

module PredP where
```
*/

A predicate defines a property that a specific term of type `A` must have.  Examples can be found at
@villages. There we defined a predicate for msgs :

#box-ref-code()[
```
Msg-Predicate : 𝓤₁ ̇
Msg-Predicate = Msg → 𝓤₀ ̇
```
]

and a predicate for `msg predicates` here:

#box-ref-code()[
```
(Msg-Predicate × Msg-or-Actor) → 𝓤₁ ̇
```
]

#box-code()[
```agda
module Pred (A : 𝓤 ̇) where

 _Pred_ : ∀ 𝓥 → 𝓤 ⊔ 𝓥 ⁺ ̇
 _Pred_ 𝓥 = (x : A) → 𝓥 ̇ 

open Pred
```
]
#note([I wonder if it is neccesary to have different levels here??])
#box-code()[
```agda
module Pred₂ {A : 𝓤 ̇} (a : A Pred 𝓥) (b : A Pred 𝓦) where
 _&&ₚ_ : A Pred (𝓥 ⊔ 𝓦)
 _&&ₚ_ x = a x × b x

 _||ₚ_ : A Pred (𝓥 ⊔ 𝓦)
 _||ₚ_ x = a x + b x

 infix 2 _⇒ₚ_
 _⇒ₚ_ : 𝓤 ⊔ 𝓥 ⊔ 𝓦 ̇
 _⇒ₚ_ = ∀ v → a v → b v

 infix 2 _⇐ₚ_
 _⇐ₚ_ : 𝓤 ⊔ 𝓥 ⊔ 𝓦 ̇
 _⇐ₚ_ = ∀ v → b v → a v

 infix 2 _⇔ₚ_
 _⇔ₚ_ : 𝓤 ⊔ 𝓥 ⊔ 𝓦 ̇
 _⇔ₚ_ = _⇒ₚ_ × _⇐ₚ_

module Pred₂' {A : 𝓤 ̇} (a : A Pred 𝓥) (b : A Pred 𝓥) where
 open Pred₂
 
 ＝→⇐⇒ₚ : a ＝ b → a ⇔ₚ b
 ＝→⇐⇒ₚ refl = (λ v z → z) , (λ v z → z)
```
]

#note()[Having both the term and its properties together is very useful. This is a technique that
needs to be used everywhere.]

#box-code()[
```agda
module ΣPred {A : 𝓤 ̇} {C : A Pred 𝓥} (σ : Σ C) where

 <_> : A
 <_> = σ .pr₁

 _str : C <_>
 _str = σ .pr₂
```
]


A property on predicates that is closed under the two operators `&&ₚ` and `||ₚ`.

#box-code()[
```agda
module _ where
 open ΣPred
 open Pred₂
 module ΣPred₂ {A : 𝓤 ̇} {C : (A Pred 𝓥) Pred 𝓦}
     (q : (s e : Σ C) → C (< s > ||ₚ < e >)) (w : (s e : Σ C) → C (< s > &&ₚ < e >)) (s e : Σ C) where

  _||_ : Σ C
  _||_ = (< s > ||ₚ < e >) , (q s e)


  _&&_ : Σ C
  _&&_ = (< s > &&ₚ < e >) , (w s e)

```
]
