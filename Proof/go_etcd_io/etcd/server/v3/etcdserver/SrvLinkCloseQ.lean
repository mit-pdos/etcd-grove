/- Lean-first. Defs tier. **`SrvLinkClose`'s steps at any fraction `q` of `γ.cur`** (codex-1 #92 7689301274, the
agreement-only ordinary batch): `skip_done_srvQ`, `closeId_srvQ`, the same proofs over `skip_doneRQ`/`writes_doneRQ`
(`ApplyThreadQ`). `hookClose_srv` has no twin: its statement is `srvApi.srvChan`'s, which holds plain `applyThread`. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `skip_done_srv` at any fraction `q`. -/
theorem skip_done_srvQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q { s with p := i } := by
  iintro #Hinv #Hp #Hlb Hst
  ihave Hw : iprop(□ (True : IProp GF) -∗ □ (True : IProp GF)) $$ []
  · iintro #H; iexact H
  have hi' : uint.Z i = uint.Z s.p + 1 := by subst hi; word
  iapply (skip_doneRQ (Rw := TRow.triv) γ q s i hp hi hlt (srvLink γr.raft.raft γw)
    iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))
    (lkStep_srvLink_skipId γ γr.raft.raft γw _ s i hp hi'
      (fun nm => idRow_of_pub γw γr E A m i hlen hid nm)
      (by
        iintro ⟨⟨Hp, -⟩, HB⟩
        iunfold srvLatePub at Hp
        icases Hp with ⟨%nm, Hp, -⟩
        iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB]))) $$ Hinv Hw [Hp Hlb] Hst
  iframe Hp Hlb

/-- `closeId_srv` at any fraction `q`. -/
theorem closeId_srvQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  iintro #Hinv #Hp #Hlb Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneRQ (Rw := TRow.triv) γ q s hp (srvLink γr.raft.raft γw)
    iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) iprop(unbumpWit γw)
    (lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm))) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb

/-- `skip_done_srv` at `applyThreadOpt γ qo` (`skip_done_srvQ` at `qo.getD (1/2)`). -/
theorem skip_done_srvOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } := by
  simp only [applyThreadOpt_eq_Q]
  exact skip_done_srvQ (qo.getD (1 : Qp).half) γ s i γr γw E A m hp hi hlt hlen hid

/-- `closeId_srv` at `applyThreadOpt γ qo` (`closeId_srvQ` at `qo.getD (1/2)`). -/
theorem closeId_srvOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗ applyThreadOpt γ qo s ={⊤}=∗
      applyThreadOpt γ qo { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  simp only [applyThreadOpt_eq_Q]
  exact closeId_srvQ (qo.getD (1 : Qp).half) γ s γr γw E A m hp hk hlen hid

end proof

end EtcdGrove
end Perennial
