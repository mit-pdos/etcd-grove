/- Lean-first (no Rocq counterpart).

**The WAL keep's crash law for a WAL opened at an image (raftcrash, piece 3, 2026-12-11; I-W, I-R)**: the instance of
`walKeep_crashK` (`robust/WalKeepK.lean`) whose WAL side is the m1 store's lent residue at a restart, and whose next
generation's WAL is m1's at-rest WAL (`WalU.walRestW`, its saved arm, piece 2).

* `walLentImgK L ℓ h m`: what the WAL store keeps of a saved WAL `h` it opened at a restart and lent to raft
  (`bootstrap.go:646-675`, `wal.Open`/`ReadAll` then raft's `RestartNode`): the area's persistent part
  (`walAreaKeepU`), the area's crash token, the lent marker at the synced mark `m` (`walLentAt`: what the store had
  synced when it lent the history), and `1 ≤ m` (an image's WAL holds a `Save`: the restart path never opens an
  unsaved WAL, `bootstrap.go:76-101` discards it), and the roots' shared invariant at the section's file-system
  instances (`walAreaInv`'s copy is at the area's, `walAreaInv_shared` converts it), the data root's share's input.
* `walU_lentImg_rest`: `walKeep_crashK`'s `hRest` at it. The area crashes first (`walU_crashAreaD`: the data root's
  share `dataIn` at once, the crash view `walCrashWal` and the closing wand to `walRestW` deferred); in raft's crash
  callback the history crashes to a prefix `j` at least both marks (`walHistH_crashK` at `max n m`, as
  `walRepR_born_crash`), non-empty (`1 ≤ m ≤ j`), whose closed files at the new generation are `walRestRep`'s saved arm.
* `walKeep_crashK_img`: `walKeep_crash.spec (skelK cl) (SDK νk.sd)` at raft's live keep, with `CW` the crash's input
  (`crashRest ∗ osInv`, m1's `CrW`), `CD` the data root's share (m1's `CrD`), `RestW := walRestW` at the next
  generation, `Proto := raftProtoX` (`raftProtoX_of_crashW`).

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepBorn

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

section img
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL store's lent residue at a restart** (see the module's docstring). -/
def walLentImgK (L : GooseLocalGS GF) (ℓ : WalU.WalLoc) (h : WalH GF) (m : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(WalU.walAreaKeepU ℓ h.toWalA ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; WalFs.walCrashTok) ∗
    walLentAt h h.md m ∗ ⌜1 ≤ m⌝ ∗ Fs.osSharedInv (L := atCtx L) h.R)

/-- **`walKeep_crashK`'s `hRest` at the lent residue** (see the module's docstring). -/
theorem walU_lentImg_rest (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (m : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := GF) γn;
    ⊢ (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK L ℓ h m) -∗
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L')) -∗
      crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V') ∗ ∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗ walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n -∗
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗ walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n)
        ={(⊤ \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
          ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
              walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
            WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ (walAbsOfHist h.md (Hs.take j) j) ∗
              ⌜∃ H m, walAbsOfHist h.md (Hs.take j) j = WalAbs.made h.md H m⌝ := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  iintro HWS ⟨Hrest, #Hos⟩ #Hcr
  imod HWS $$ Hcr with Hk
  iunfold walLentImgK at Hk
  icases Hk with ⟨#Hkp, Hct, Hl, %hm, #Hsh⟩
  imod WalU.walU_crashAreaD L L' ℓ Q hQ V' h.R h.toWalA $$ Hkp Hct Hcr Hos Hsh Hrest with ⟨Hin, %W', Hcw, HK⟩
  imodintro
  isplitl [Hin]
  · iexists h.R; iexact Hin
  iintro %Hs %n %_ - - HH #Hn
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
  have hsub : Hp.take p <+: Hs.take j := by
    have h1 : Hp.take p = Hs.take p := by
      obtain ⟨t, rfl⟩ := hpre
      rw [List.take_append_of_le_length hpm.1]
    have e2 : Hs.take p = (Hs.take j).take p := by rw [List.take_take]; congr 1; omega
    rw [h1, e2]
    exact List.take_prefix _ _
  have hne : walNz (Hs.take j) ≠ [] := by
    intro e
    have := Nat.le_trans hpm.2 (walNz_prefix hsub).length_le
    rw [e] at this; simp at this; omega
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
  ipureintro; exact ⟨_, _, rfl⟩

/-- **The WAL keep's crash law for a WAL opened at an image** (see the module's docstring). -/
theorem walKeep_crashK_img (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64)
    (νk : WalNamesK GF) (h : WalH GF) (m : Nat) (WLb : Nat → IProp GF)
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; ∀ j, WLb j ⊢ rnCommitLb νk.γc j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvStor (GF := GF) γn;
    walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb (walHandedNz νk.ν)
      iprop(rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗ ∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝)
      iprop(£ 1 ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗
        (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK L ℓ h m))
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w ∗ ⌜∃ H m, w = WalAbs.made h.md H m⌝)) (raftProtoX γn.cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  refine walKeep_crashK γn id νk h (fun w => iprop(WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w ∗ ⌜∃ H m, w = WalAbs.made h.md H m⌝)) (raftProtoX γn.cl id) _ _ _
    WLb hWLb (walU_lentImg_rest L L' ℓ Q hQ V' γn id νk h m) ?_
  intro S σ l Hc
  iintro HS Hv %hf #Hsc #Hl
  iapply (raftProtoX_of_crashW γn.cl id S σ l Hc h.md hf) $$ HS Hv Hsc Hl

end img

end Skel
end etcd_dist
end EtcdGrove
end Perennial
