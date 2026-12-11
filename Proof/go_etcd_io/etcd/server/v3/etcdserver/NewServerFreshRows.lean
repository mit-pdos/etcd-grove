/- Lean-first (no Rocq counterpart).

**The first start's bundles, as entailments** (moved out of `NewServerOneProof.lean`, names and statements unchanged,
2026-12-10, d4-hSC: the component custody's lent first start, `robust/HSCFLent.lean`, a defs module, reads them too):
`envOk_elim`, `kvMember_elim`, `srvLeaseRun_fresh`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApiFirst

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem envOk_elim :
    MemberDir.envOk (GF := GF) ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      ⌜EtcdVerifyOff (GF := GF) ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 48 ∧
        apply.backendUnderQuota ∧ storage.diskOk⌝ := by
  unfold MemberDir.envOk; exact .rfl

theorem kvMember_elim (ρ : ReqNames) (E₀ : apply.AEnv GF) :
    MemberDir.kvMember ρ E₀ ⊢
      ⌜ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain true false false ∧ ρ.rd.kv.log0 = [[], []] ∧
        E₀.Nx = srvApi.kvNx ρ.rd⌝ ∗
      kvInv ρ.rd.raft ρ.rd.kv ∗ srvApi.newServerStoreFreshA E₀.γs ∗
      ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      srvReadNamesFreshNK ρ.rd ∗ srvLateFresh (GF := GF) ρ := by
  unfold MemberDir.kvMember MemberDir.kvFresh
  iintro ⟨%h, #Hinv, ⟨Hkvs, Hcok, Hrev, Hrd⟩, Hlw⟩
  iframe Hinv Hkvs Hcok Hrev Hrd Hlw
  ipureintro; exact h

/-- A first start's lease rows are the one triple's at the empty data (no recovered lease). -/
theorem srvLeaseRun_fresh (srv : Loc) (E : apply.AEnv GF) (m : lease.Mode) (vs : List w64)
    (ctxs : List (List w8)) :
    lease.srvInv srv E m ∗ leaseTTLRowR srv vs ⊢
      MemberDir.srvLeaseRun (GF := GF) srv E m vs (.fresh ctxs) ∅ := by
  unfold MemberDir.srvLeaseRun
  iintro ⟨#Hi, Hr⟩
  ihave #Hi := lease.srvInv_srvInvAt srv E m $$ Hi
  isplitl []
  · iexists [], [], (W64 0)
    isplitr
    · ipureintro
      refine ⟨?_, rfl⟩
      have hLe : ((∅ : backend.Data).lookup go!"lease").getD ∅ = ∅ := rfl
      rw [hLe]; simp [backend.bktEnts]
    have h1 : lease.recMap (([] : List (w64 × w64 × w64)).zip ([] : List Loc)) = ∅ := rfl
    have h2 : lease.recTTLs (W64 0) ([] : List (w64 × w64 × w64)) = ∅ := rfl
    rw [h1, h2]
    iexact Hi
  iexact Hr

end proof

end EtcdGrove
end Perennial
