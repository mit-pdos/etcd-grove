/-
**A size store by a caller holding a level's visible fields lent, not frozen** (#81 s8r, W-b,
2026-12-05; coordinator-E #81 7430111726): `proto.Size` of a message one of whose levels is still open
(a reply's `ResponseHeader`, whose ids the gRPC layer's `header.fill` writes later) recomputes and stores
that level's size cache like any other. The caller holds the level's fields lent (`R`, at fractions of
its own), so it cannot set the size cache's flag (`pbCacheSt`'s `some n` freezes the cells for good);
but if the flag is already set, the frozen cells agree with what it holds, so the size it stores is the
one the flag recorded. Either way the invariant is kept. Generic in the type (its `PbLevelCells`).
-/
module

public import Proof.go_etcd_io.raft.v3.InvPbCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A store by a recomputing size call of a lent level keeps the flag's claim**: the storer holds
`R`, under which any frozen cells of the level have the size `s` it computed (`hag`), and stores `v`,
`cacheStore s` when `s` fits an `int`. Unset, the flag stays unset (it says nothing of the cache); set to
`n`, the cells it froze have size `s = n`, so the store keeps it (`pbCacheSt_store_set`). -/
theorem pbCacheSt_store_lent (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName)
    (sc : w32) (o : Option Nat) (s : Nat) (v : w32) (hv : s < 2 ^ 63 → v = cacheStore s)
    (R : IProp GF) (E : CoPset) (hag : ∀ n, pbCells (GF := GF) T l uf n ⊢ R -∗ R ∗ ⌜n = s⌝) :
    pbCacheSt (GF := GF) T l uf γ sc o ⊢ R -∗ |={E}=> R ∗ ∃ o', pbCacheSt T l uf γ v o' := by
  cases o with
  | none =>
    rw [show pbCacheSt (GF := GF) T l uf γ sc none = pbCacheSt T l uf γ v none from rfl]
    iintro Ho HR
    imodintro
    iframe HR
    iexists none
    iexact Ho
  | some n =>
    rw [show pbCacheSt (GF := GF) T l uf γ sc (some n) =
      iprop(dghostVar γ DFrac.discard (some n) ∗ ⌜sc = cacheStore n ∧ n < 2 ^ 63⌝ ∗
        pbCells T l uf n) from rfl]
    iintro ⟨#Hg, %Hsc, #Hc⟩ HR
    ihave ⟨HR, %hn⟩ := hag n $$ Hc HR
    subst hn
    imod pbCacheSt_store_set T l uf γ sc (some n) n v hv $$ [] Hc with ⟨%o', Ho, -⟩
    · rw [show pbCacheSt (GF := GF) T l uf γ sc (some n) =
        iprop(dghostVar γ DFrac.discard (some n) ∗ ⌜sc = cacheStore n ∧ n < 2 ^ 63⌝ ∗
          pbCells T l uf n) from rfl]
      iframe Hg Hc
      ipureintro; exact Hsc
    imodintro
    iframe HR
    iexists o'
    iexact Ho

end lemmas

end EtcdGrove
end Perennial
