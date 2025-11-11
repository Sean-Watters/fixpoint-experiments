
module Type.Substitution where

open import Type.Base
open import Data.Nat
open import Data.Thinning.Base as Th
open Th.Fin
open import Data.Vec
open import Data.Vec.Snoc

-- If the termination checker knew about functoriality, then this would be so easy. But it can't see though
-- map, so we need to do this whole mutual song and dance.
mutual
  rename : ∀ {n m} → n ⊑ m → Ty n → Ty m
  rename ρ `0` = `0`
  rename ρ `1` = `1`
  rename ρ (`⨄` ts) = `⨄` ((rename-vec ρ ts))
  rename ρ (``×`` ts) = ``×`` ((rename-vec ρ ts))
  rename ρ (`μ` t) = `μ` rename (inj ρ) t
  rename ρ (`ν` t) = `ν` rename (inj ρ) t
  rename ρ (`var` x) = `var` (x ⨾ ρ)
  rename-vec : ∀ {n m l} → n ⊑ m → Vec (Named Ty n) l → Vec (Named Ty m) l
  rename-vec ρ [] = []
  rename-vec ρ (ts -, (name ≔ x)) = (rename-vec ρ ts) -, (name ≔ (rename ρ x))

weaken : ∀ {n} → Ty n → Ty (suc n)
weaken = rename (pad (Th.id _))
