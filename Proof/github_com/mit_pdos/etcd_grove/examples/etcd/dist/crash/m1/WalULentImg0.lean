/- Lean-first (no Rocq counterpart).

**The WAL store's lent residue at any synced mark** (T1 lead 18; W45 P1.d', the gate's `crash` at the WAL side; I-W,
I-F): `real/WalKeepImg.lean`'s `walLentImgK`/`walU_lentImg_rest` without the restart's `1 ≤ m`, for the first boot's
crash inside the first `Save` (`m1/WalP1Gate.lean`). Since G1 (ledger W45 Addenda 9-10) a cut that kept no write has a
representation, `WalU.walRestRep`'s torn blank arm, so `walU_lentImg_rest0` needs no positive mark.

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepImg

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walNz walNz_prefix WalAbs walAbsOfHist walAbsOfHist_cons walReadsOf walHistH_crashK walKeep_crashK
  raftProtoX_of_crashW SDK walLentAt)

section cut
variable [GooseExts]

/-- **Where a crash's next-generation WAL state comes from** (I-W; W45 P1.d', the gate's `crash` in the keep's form,
T1 lead 22): the state `w` is the cut `j` of the kit's history `Hs`, from its synced mark `n` on, at the member's
metadata `md`, reading `σ`; `F Hs n` is what the crash law knows of the history and its mark (the
keep's crash law: `walSnapHistR`; the gate's interface: `P1Iface.FreshHist`). `walRestW` forgets the history, and
`WalP1Gate`'s floor needs it to split the cut on its writes. -/
def walP1Cut (F : WalHist → Nat → Prop) (md : Robust.WalMeta) (w : WalAbs) : Prop :=
  ∃ (Hs : WalHist) (n j : Nat) (σ : StorContents), F Hs n ∧ n ≤ j ∧
    j ≤ Hs.length ∧ walRead (Hs.take j) = some σ ∧ w = walAbsOfHist md (Hs.take j) j

/-- **What the WAL keep's crash law knows of the history it crashes** (I-W; `walKeep_crashK`'s callback premise): at a
zero synced mark the history has a snapshot record alone (`snapLone`). -/
def walSnapHistR (Hs : WalHist) (n : Nat) : Prop := n = 0 → snapLone Hs

/-- A cut state is made at the cut's metadata. -/
theorem walP1Cut_made {F : WalHist → Nat → Prop} {md : Robust.WalMeta} {w : WalAbs}
    (h : walP1Cut F md w) : ∃ H m, w = WalAbs.made md H m := by
  obtain ⟨Hs, _, j, _, _, _, _, _, rfl⟩ := h
  exact ⟨_, _, rfl⟩

end cut

section img0
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The lent residue at any synced mark** (I-W, I-R; P1.d', the gate's `crash` at the WAL side): `walLentImgK`'s
rows without `1 ≤ m`, the store's residue once a first boot's `Start` has lent the created WAL (mark 0: nothing synced
yet). (WAL lead 49, option (A)'s carry) With `walPreZ` of the directory: the WAL was created this generation (the
store's lent arm has it from `Create`'s commit), so its crash's pre-crash history is its own or `[]`
(`walHistH_preCrashZ`). Its `1 ≤ m` is what lets `walU_lentImg_rest` refute a blank cut. -/
def walLentImgK0 (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (h : WalH GF) (m : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(WalU.walAreaKeepU ℓ h.toWalA ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; WalFs.walCrashTok) ∗
    walLentAt h h.md m ∗ Fs.osSharedInv (L := atCtx L) h.R ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; WalFs.walPreZ h.dir))

/-- The restart's residue is one at its (positive) mark, for a WAL created this generation (`walPreZ`). -/
theorem walLentImgK_to0 (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (h : WalH GF) (m : Nat) :
    walLentImgK L ℓ h m ∗ (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; WalFs.walPreZ h.dir) ⊢
      walLentImgK0 L ℓ h m := by
  iintro ⟨Hk, #Hz⟩
  iunfold walLentImgK at Hk
  icases Hk with ⟨#Hkp, Hct, Hl, -, #Hsh⟩
  iunfold walLentImgK0
  iframe Hkp Hct Hl Hsh Hz

/- (W02 `hVseTorn`, #92, 2026-12-14) `walU_lentImg_rest0` and `walKeep_crashK_img0` (unused: the member's lent
crash is `WalCrashBF.walU_lentImg_restBFR`/`walKeep_crashK_imgBFR`) were removed: the torn blank arm now carries
`WalFs.walPreLone`, whose producer at a blank cut needs the mark's blank-prefix fact (`SnapLoneK`'s guard,
`walKeep_crashKBF.law`'s callback), which `walKeep_crashK`'s callback does not pass. -/

end img0

end Skel
end etcd_dist
end EtcdGrove
end Perennial
