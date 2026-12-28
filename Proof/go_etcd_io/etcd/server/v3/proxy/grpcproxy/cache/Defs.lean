/- The cache mutex protects the compaction floor and the reverse index.
   The index is a separate resource since Compact leaves it untouched. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

def cacheLockInv (c : Loc) (R : Qp → IProp GF) (q : Qp) : IProp GF :=
  iprop(∃ r : w64, c.[cache, go!"compactedRev"] ↦{DFrac.own q} r ∗
    ⌜-1 ≤ sint.Z r⌝ ∗ R q)

abbrev cacheGuard (c : Loc) (R : Qp → IProp GF) : IProp GF :=
  sync.isRWMutexGuard (structFieldRef cache go!"mu" c) (cacheLockInv c R)

instance cacheLockInv_fractional (c : Loc) (R : Qp → IProp GF) [hr : Fractional R] :
    Fractional (cacheLockInv c R) where
  fractional a b := by
    have split : ∀ r : w64, (c.[cache, go!"compactedRev"] ↦{DFrac.own (a + b)} r : IProp GF) ⊣⊢
        c.[cache, go!"compactedRev"] ↦{DFrac.own a} r ∗ c.[cache, go!"compactedRev"] ↦{DFrac.own b} r :=
      fun r =>
      (typedPointsto_dfractional (GF := GF) (structFieldRef cache go!"compactedRev" c) r).dfractional
        (DFrac.own a) (DFrac.own b)
    unfold cacheLockInv
    refine ⟨?_, ?_⟩
    · iintro ⟨%r, Hr, %h, HR⟩
      icases (split r).1 $$ Hr with ⟨Ha, Hb⟩
      icases (hr.fractional a b).1 $$ HR with ⟨HA, HB⟩
      isplitl [Ha HA]
      · iexists r; iframe Ha HA; ipureintro; exact h
      · iexists r; iframe Hb HB; ipureintro; exact h
    · iintro ⟨⟨%r, Ha, %h, HA⟩, %s, Hb, -, HB⟩
      ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Ha Hb
      subst s
      iexists r
      isplitl [Ha Hb]
      · iapply (split r).2; iframe
      isplitr
      · ipureintro; exact h
      iapply (hr.fractional a b).2; iframe

end Perennial.EtcdGrove.grpcproxy
