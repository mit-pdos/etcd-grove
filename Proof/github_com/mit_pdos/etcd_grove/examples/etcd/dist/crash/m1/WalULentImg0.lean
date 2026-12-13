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

/-- **`walKeep_crashK`'s `hRest` at the lent residue, at any mark** (I-W, I-F; P1.d', finding G1 closed at the crash):
`walU_lentImg_rest` without `1 ≤ m`. A cut that kept no write (a torn or blank first `Save`) is `walRestRep`'s torn
blank arm (`walFilesZ` at `made md [] 0`, G1); a written cut is its saved arm, as before. -/
theorem walU_lentImg_rest0 (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (m : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := GF) γn;
    ⊢ (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK0 L ℓ h m) -∗
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L')) -∗
      crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V') ∗ ∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗ walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n -∗
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n)
        ={(⊤ \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
          ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
              walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
            WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ (walAbsOfHist h.md (Hs.take j) j) ∗
              ⌜walP1Cut walSnapHistR h.md (walAbsOfHist h.md (Hs.take j) j)⌝ := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  iintro HWS ⟨Hrest, #Hos⟩ #Hcr
  imod HWS $$ Hcr with Hk
  iunfold walLentImgK0 at Hk
  icases Hk with ⟨#Hkp, Hct, Hl, #Hsh, -⟩
  imod WalU.walU_crashAreaD L L' ℓ Q hQ V' h.R h.toWalA $$ Hkp Hct Hcr Hos Hsh Hrest with ⟨Hin, %W', Hcw, HK⟩
  imodintro
  isplitl [Hin]
  · iexists h.R; iexact Hin
  iintro %Hs %n %hsl - - HH #Hn
  iunfold walLentAt at Hl
  icases Hl with ⟨⟨%p, %Hp, #Hm, #Hlb, %hpm⟩, %hl⟩
  obtain ⟨-, id', cid, hid⟩ := hl
  icases walHistH_lb_agree h Hs Hp true $$ [HH Hlb] with ⟨HH, %hpre⟩
  · iframe HH Hlb
  ihave #Hk2 : (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W;
      WalFs.walSyncedLb h.dir h.γ.inc (max n p)) $$ []
  · rcases Nat.le_total n p with hnm | hmn
    · rw [Nat.max_eq_right hnm]; iexact Hm
    · rw [Nat.max_eq_left hmn]; iexact Hn
  icases walHistH_crashK h W' Hs (max n p) id' cid hid $$ [Hcw HH Hk2] with ⟨HH, %j, %hj, Hf⟩
  · iframe Hcw HH Hk2
  imodintro
  iframe HH
  iexists j
  isplitr
  · ipureintro; exact ⟨by omega, hj.2⟩
  iintro %σ %hσ
  ihave HF := Hf $$ %σ %hσ
  have hcut : walP1Cut walSnapHistR h.md (walAbsOfHist h.md (Hs.take j) j) :=
    ⟨Hs, n, j, σ, hsl, by omega, hj.2, hσ.1, rfl⟩
  by_cases hz : walNz (Hs.take j) = []
  · -- (G1) no write kept: the torn blank arm
    have he := Perennial.EtcdGrove.Robust.walAbsOfHist_nz_nil h.md j hz
    isplitl
    · rw [he]
      iapply HK
      simp only [WalU.walRestRep]
      isplitr
      · ipureintro; trivial
      iright
      iexists 0, σ, id', cid
      isplitl
      · iunfold Perennial.EtcdGrove.Robust.walFilesZ
        iexists Hs.take j
        iframe HF
        ipureintro; exact hz
      · ipureintro; exact hid
    ipureintro; exact hcut
  have hne : walNz (Hs.take j) ≠ [] := hz
  obtain ⟨c, H, he⟩ := walAbsOfHist_cons h.md j hne
  have hr : c :: H = walReadsOf (Hs.take j) := by
    simp only [Perennial.EtcdGrove.Robust.walAbsOfHist] at he
    injection he with _ h2 _
    exact h2.symm
  isplitl
  · rw [he]
    iapply HK
    simp only [WalU.walRestRep]
    iexists 0, σ, id', cid, Hs.take j
    iframe HF
    ipureintro
    exact ⟨hid, by rw [List.take_take, Nat.min_self], hr⟩
  ipureintro; exact hcut


/-- **The WAL keep's crash law at any synced mark** (I-W, I-R; P1.d'): `walKeep_crashK_img` over `walLentImgK0` and
`walU_lentImg_rest0`, so a first boot's crash inside the first `Save` (mark 0) is covered, its zero-write cut at
`walRestRep`'s torn blank arm. (T1 lead 22) The next generation's state comes with its cut (`walP1Cut`), which the P1
gate's floor splits on its writes. -/
theorem walKeep_crashK_img0 (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64)
    (νk : WalNamesK GF) (h : WalH GF) (m : Nat) (WLb : Nat → IProp GF)
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; ∀ j, WLb j ⊢ rnCommitLb νk.γc j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvStor (GF := GF) γn;
    walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb (walHandedNz νk.ν)
      iprop(rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗ ∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝)
      iprop(£ 1 ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗
        (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK0 L ℓ h m))
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w ∗ ⌜walP1Cut walSnapHistR h.md w⌝)) (raftProtoX γn.cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  refine walKeep_crashK γn id νk h (fun w => iprop(WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w ∗ ⌜walP1Cut walSnapHistR h.md w⌝)) (raftProtoX γn.cl id) _ _ _
    WLb hWLb (walU_lentImg_rest0 L L' ℓ Q hQ V' γn id νk h m) ?_
  intro S σ l Hc
  iintro HS Hv %hf #Hsc #Hl
  iapply (raftProtoX_of_crashW γn.cl id S σ l Hc h.md hf) $$ HS Hv Hsc Hl

end img0

end Skel
end etcd_dist
end EtcdGrove
end Perennial
