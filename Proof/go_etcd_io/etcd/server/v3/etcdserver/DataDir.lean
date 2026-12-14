/- Lean-first (no Rocq counterpart).

The partial keep row a first start proves (`srvKeepRowP`, CS-6) and the entailments `NewServer.wp_proof` uses on it:
its stop token (`srvKeepRowP_stop`), the WAL area's keep from an open share (`storage_walOpen_keep`), and the keep-mode
built part recombined with the stop's token (`srvBuiltGK_unkeep`). (Until one-spec M3, 2026-12-06, also the drafts'
vocabulary `DataDir`, `srvKeepRow` and its lemmas, deleted with the draft corollaries.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnK

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## The partial keep row (CS-6): free of the file system extension's instances -/

section keepP
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (CS-6, 2026-12-02) **The partial keep row** a first start proves today (`NewServer.wp_proofGAtA_keeps`):
`srvKeepRow` without the durable spine `member/snap` and the root geometry `(dd, jd) ∈ h.R`, `(h.r, h.jr) ∈ h.R`,
`h.r ≠ dd`, `IsUnder h.r h.dir` (decision (B)), and with the WAL directory as the proof has it, `h.dir = wd` (the
caller's `cfg.DedicatedWALDir'`; `srvWalDirOf dd` waits for (B) too). `srvKeepRowP_row` gives `srvKeepRow` back
from the missing facts. -/
def srvKeepRowP (γ : SrvRaft) (id : w64) (dd wd : GoString) (γrn : RNNames GF) : IProp GF :=
  iprop(srvSnapKeep γ id dd ∗
    ∃ (νk : WalNamesK GF) (h : WalH GF) (cid : w64),
      ⌜γrn.node = γ ∧ γrn.id = id ∧ νk = γrn.walK ∧ h = γrn.wal.h ∧ h.dir = wd ∧ h.md = walMetaEnc id cid⌝ ∗
      srvDurKeep γ id νk h ∗ srvWalKeep h)

/-- (CS-6) The partial keep row holds the run's stop token (the rest dropped: affine). -/
theorem srvKeepRowP_stop (γ : SrvRaft) (id : w64) (dd wd : GoString) (γrn : RNNames GF) :
    srvKeepRowP γ id dd wd γrn ⊢ token γrn.wal.stop := by
  unfold srvKeepRowP srvDurKeep
  iintro ⟨-, %νk, %h, %cid, %Hq, ⟨-, -, -, Hst⟩, -⟩
  obtain ⟨-, -, rfl, -⟩ := Hq
  iexact Hst

/-- (CS-6) **The WAL area's keep from an open share**: the share's persistent area facts (`walAreaOk`'s `walInv`
and `osSharedInv`) with the area's crash token are `srvWalKeep`; the share stays. -/
theorem storage_walOpen_keep [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (h : WalH GF) (q : Qp) :
    storage.walOpen h q ∗ (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ⊢
      storage.walOpen h q ∗ srvWalKeep h := by
  unfold storage.walOpen srvWalKeep
  iintro ⟨⟨Ho, #Ha, #Hl⟩, Hct⟩
  iframe Ho Ha Hl Hct
  unfold WalFs.walAreaOk
  icases Ha with ⟨#Hi, -, #Hs, -⟩
  iframe Hi Hs

/-- `rnWalTokL_keep` backwards: the stop's token and the keep-mode share give the loop's whole share. -/
theorem rnWalTokL_unkeep (γ : RNNames GF) (r : Loc) :
    token γ.wal.stop ∗ rnWalTokLK γ r ⊢ rnWalTokL γ r := by
  unfold rnWalTokL rnWalTokLK
  iintro ⟨Hs, H1, H2⟩
  iframe Hs H1 H2

/-- `srvBuiltG_keep` backwards: the stop's token and the keep-mode built part give `srvBuiltG`. -/
theorem srvBuiltGK_unkeep (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (NX : Prop := lease.leasesNoExpiry) :
    token γn.wal.stop ∗ srvBuiltGK s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N NX ⊢
      srvBuiltG s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N (rnWalTokL γn (srvRAddr s)) NX := by
  unfold srvBuiltGK srvBuiltG
  iintro ⟨Hs, H1, H1b, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, Hwtl, Hrest⟩
  ihave Hwtl := rnWalTokL_unkeep (GF := GF) γn (srvRAddr s) $$ [Hs Hwtl]
  · iframe Hs Hwtl
  iframe H1 H1b H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hwtl Hrest

end keepP

end EtcdGrove
end Perennial

end
