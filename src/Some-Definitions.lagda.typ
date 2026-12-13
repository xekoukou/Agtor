#import "common.typ": *

#show: init-color-my-agda


= Some Definitions

/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
```
*/

#box-code()[
```agda
module Some-Definitions where

_⇔_ : (A B : 𝓦 ̇) → 𝓦 ̇
A ⇔ B = (A → B) × (B → A)
```
]
