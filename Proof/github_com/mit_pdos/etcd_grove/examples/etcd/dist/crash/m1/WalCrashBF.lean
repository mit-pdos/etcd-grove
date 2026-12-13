/- Lean-first (no Rocq counterpart).

**The fresh WAL's crash law with the member's floor** (I-W; W02's `ImgR.walCrash`, the coordinator's ruling #92
7673737421, WAL lead 8). `walKeep_crashK_img0` gives the next generation's state at the crash's cut, but nothing ties a
written cut's commit to the boot batch (`savedBootR`, which `member`'s `RestW` asks for). The fact is the history's
`walBootFirst` (`WalG2Prefix`): carried beside `walHistCertsK` in the crash callback's bundle (codex-1's shape, #92
7673772814), the cut's own facts then give the endpoint (`WalP1Gate.walP1_cutRest_cb`).

- `walKeep_crashKBF.law`: **named (moved)**. `walKeep_crashK`'s statement with `⌜walBootFirst γn.cl.bootLen Hs⌝`
  added to `hRest`'s bundle. Producer: codex-1, once `rnDurInvK`'s history row carries `walBootFirst` (then
  `rnDurK_crashW.law`'s callback and `walKeep_crashK`'s `hRest` take it, and `walKeep_crashK` proves the law).
- `walU_lentImg_restBF`: the producer of that `hRest` at the lent residue, `RestW` with `savedBootR`.
- `walKeep_crashK_imgBF`: the crash law at the lent residue with `savedBootR` at every cut.

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULentImg0
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalP1Cut

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walHistH_crashK walKeep_crashK raftProtoX_of_crashW SDK walLentAt)
open WalKeepR (savedBootR savedMetaR)

section bf
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL keep's crash law, its callback given the history's boot floor** (I-W; named, moved: producer codex-1,
`walBootFirst` in `rnDurInvK`'s history row, #92 7673772814): `walKeep_crashK`'s statement with
`⌜walBootFirst γn.cl.bootLen Hs⌝` beside `walHistCertsK` in `hRest`'s bundle. The first write of raft's WAL history is
the boot `Save` (`raft/bootstrap.go:52-79`), so the floor is a fact of the history raft's owner keeps, as the
certificates are. -/
abbrev walKeep_crashKBF.law : Prop :=
  ∀ (L : GooseLocalGS GF) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF)
    (RestW Proto : WalAbs → IProp GF) (WS CW CD : IProp GF) (WLb : Nat → IProp GF),
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvStor (GF := GF) γn;
    (∀ j, WLb j ⊢ rnCommitLb νk.γc j) →
    (⊢ WS -∗ CW -∗ crashed ={⊤}=∗ CD ∗ ∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗ ⌜WalG2Prefix.walBootFirst γn.cl.bootLen Hs⌝ -∗
        walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n -∗
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n)
        ={(⊤ \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
          ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
              walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
            RestW (walAbsOfHist h.md (Hs.take j) j)) →
    (∀ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist),
      ⊢ raftState γn.cl id S -∗ nodeVacant γn.cl id -∗
        ⌜StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ ∧ walRead Hc = some σ⌝ -∗
        walSnapCert γn.cl σ -∗ isCommittedLogLb γn.cl l -∗ Proto (walAbsOfHist h.md Hc Hc.length)) →
    walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb
      iprop(rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗ ∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝)
      iprop(£ 1 ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗ WS) CW CD RestW Proto

/-- **The `hRest` of `walKeep_crashKBF.law` at the lent residue** (I-W, I-F): `walU_lentImg_rest0` with the cut's
endpoint from the history's floor (`walP1_cutRest_cb`): every cut the crash keeps is `savedBootR` at the member `id`
whose metadata the WAL holds (`hmd`). A blank cut has no contents, so the floor is only needed at a written one. -/
theorem walU_lentImg_restBF (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (m : Nat) (hmd : ∃ cid, h.md = walMetaEnc id cid) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := GF) γn;
    ⊢ (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK0 L ℓ h m) -∗
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L')) -∗
      crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V') ∗ ∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗ ⌜WalG2Prefix.walBootFirst γn.cl.bootLen Hs⌝ -∗
        walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n -∗
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n)
        ={(⊤ \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
          ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
              walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
            WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ (walAbsOfHist h.md (Hs.take j) j) ∗
              ⌜savedBootR γn.cl id (walAbsOfHist h.md (Hs.take j) j)⌝ := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  iintro HWS ⟨Hrest, #Hos⟩ #Hcr
  imod HWS $$ Hcr with Hk
  iunfold walLentImgK0 at Hk
  icases Hk with ⟨#Hkp, Hct, Hl, #Hsh⟩
  imod WalU.walU_crashAreaD L L' ℓ Q hQ V' h.R h.toWalA $$ Hkp Hct Hcr Hos Hsh Hrest with ⟨Hin, %W', Hcw, HK⟩
  imodintro
  isplitl [Hin]
  · iexists h.R; iexact Hin
  iintro %Hs %n %hsl %hb - - HH #Hn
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
  icases WalP1Gate.walP1_cutRest_cb { h.toWalA with W := W' } γn.cl id' cid h.md hid Hs j σ hj.2 hσ hb $$ HF with
    ⟨Hrep, %hend⟩
  isplitl [HK Hrep]
  · iapply HK; iExactEq Hrep; rfl
  ipureintro
  intro σ' hσ'
  obtain ⟨cid0, hcid0⟩ := hmd
  refine ⟨⟨cid0, by rw [WalKeepR.savedMetaR_hist]; exact hcid0⟩, ?_⟩
  rcases hend with he | ⟨-, -, hsb⟩
  · rw [he] at hσ'; simp [WalAbs.contents?] at hσ'
  · exact (hsb σ' hσ').2

/-- **The WAL keep's crash law at the lent residue, with the member's floor** (I-W, I-R; W02's `ImgR.walCrash`):
`walKeep_crashK_img0` over `walKeep_crashKBF.law`, every cut it keeps `savedBootR` at the member `id`. -/
theorem walKeep_crashK_imgBF (hBF : walKeep_crashKBF.law (GF := GF))
    (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64)
    (νk : WalNamesK GF) (h : WalH GF) (m : Nat) (hmd : ∃ cid, h.md = walMetaEnc id cid) (WLb : Nat → IProp GF)
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; ∀ j, WLb j ⊢ rnCommitLb νk.γc j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvStor (GF := GF) γn;
    walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb
      iprop(rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗ ∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝)
      iprop(£ 1 ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗
        (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK0 L ℓ h m))
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w ∗ ⌜savedBootR γn.cl id w⌝)) (raftProtoX γn.cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  refine hBF L γn id νk h (fun w => iprop(WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w ∗ ⌜savedBootR γn.cl id w⌝))
    (raftProtoX γn.cl id) _ _ _ WLb hWLb (walU_lentImg_restBF L L' ℓ Q hQ V' γn id νk h m hmd) ?_
  intro S σ l Hc
  iintro HS Hv %hf #Hsc #Hl
  iapply (raftProtoX_of_crashW γn.cl id S σ l Hc h.md hf) $$ HS Hv Hsc Hl

end bf

end Skel
end etcd_dist
end EtcdGrove
end Perennial
