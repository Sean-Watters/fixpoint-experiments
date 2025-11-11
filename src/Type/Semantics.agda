{-# OPTIONS --rewriting --sized-types #-}
module Type.Semantics where

open import Data.Unit
open import Data.Nat
open import Data.Vec as Vec
open import Data.Vec.Snoc
open import Data.Product
open import Data.Sum as Sum
open import Data.Container.Indexed.Fam renaming (⟦_⟧ to ⟨⟦_⟧⟩)
open import Data.Container.Indexed.Fam.SizedTypes
open import Function
open import Relation.Binary.PropositionalEquality hiding (J)

open import Data.Thinning.Base as Th hiding (id)
open Th.Fin

open import Type.Base

-- -- (n*J)+J = (n+1)*J
-- dist-fin : ∀ {n} {J : Set} → (Fin n × J) ⊎ J → Fin (suc n) × J
-- dist-fin (inj₁ (n , j)) = (fsuc n) , j
-- dist-fin (inj₂ j) = fzero {zeros} , j

AsCont : ∀ {n} → Ty n → Container (Fin n) ⊤
AsCont `0` = ⟨0⟩
AsCont `1` = ⟨1⟩
-- This is the thing we want, but the termination checker doesn't know about functoriality.
-- AsCont (`⨄` tys) = ⟨Σₙ⟩ (Vec.map (AsCont ∘ val) tys)
AsCont (`⨄` []) = ⟨0⟩
AsCont (`⨄` (tys -, (n ≔ ty))) = (AsCont ty) ⟨+⟩ AsCont (`⨄` tys)
-- Likewise:
-- AsCont (``×`` tys) = ⟨Πₙ⟩ (Vec.map (AsCont ∘ val) tys)
AsCont (``×`` []) = ⟨0⟩
AsCont (``×`` (tys -, (n ≔ ty))) = (AsCont ty) ⟨×⟩ AsCont (``×`` tys)
AsCont (`μ` ty) = ⟨μ⟩ (⟨mapI⟩ Sum.[ fsuc , const Fin.zero ] (AsCont ty))
AsCont (`ν` ty) = ⟨ν⟩ (⟨mapI⟩ Sum.[ fsuc , const Fin.zero ] (AsCont ty))
AsCont (`var` x) = {!!} -- (const ⊤) ◃ λ { _ y → x ≡ y}


-- ⟦_⟧'' : ∀ {n} → Ty n → Vec (J → Set) n → (J → Set)
-- ⟦ ty ⟧'' Γ = ⟨⟦ AsCont ty ⟧⟩ (uncurry $ Vec.lookup Γ ∘ finIsoTo)

⟦_⟧' : ∀ {n} → Ty n → Vec Set n → Set
⟦ ty ⟧' Γ = ⟨⟦ AsCont ty ⟧⟩ (Vec.lookup Γ ∘ finIsoTo) _

interpret-context : ∀ {n} → Context n → Vec Set n
interpret-context [] = []
interpret-context (Γ -, (name ≔ ty))
  = let ss = interpret-context Γ
    in ss -, ⟦ ty ⟧' ss

-- So we get agda sets for our types
⟦_⟧ : ∀ {n} → Ty n → Context n → Set
⟦ ty ⟧ Γ = ⟦ ty ⟧' (interpret-context Γ)


--------------
-- Examples --
--------------

open import Type.Examples
open import Relation.Binary.Isomorphism

module _ where
  `ℕ` : Ty 0
  `ℕ` = `μ` ("ze" ≔ `1`) `+` ("const" ≔ `var` Fin.zero)

  ℕ' : Container ⊤ ⊤
  ℕ' = ⟨μ⟩ (⟨1⟩ ⟨+⟩ {!!})

  ℕ'-unfold : Container ⊤ ⊤
  ℕ'-unfold = ⟨1⟩ ⟨+⟩ (⟨μ⟩ (⟨1⟩ ⟨+⟩ {!!}))

  ⟦_⟧₀ : Container ⊤ ⊤ → Set
  ⟦ C ⟧₀ = ⟨⟦ C ⟧⟩ (const ⊤) tt

  to-unfold : ⟦ ℕ' ⟧₀ → ⟦ ℕ'-unfold ⟧₀
  to-unfold (S , P) = {!!} , {!!}

  tonat : ⟨⟦ ℕ' ⟧⟩ (const ⊤) tt → ℕ
  tonat (S , P) = {!!}
