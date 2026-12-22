/- Lean-first (no Rocq counterpart).

**`walR.open.spec`'s realization over the restart store** (raftcrash piece 4, the open's step 5; ledger 2026-12-12,
piece 4 amendments 9-10; I-W, I-R). The families `RestartWI` names for the open, at the restart store:
- the code's handle `walCodeR` (`ImgR.CodeW`'s): `walCodeRC` at the WAL's incarnation;
- `newestRR`/`snapsRR` (`RestartWI.newestR`/`snapsR`): pure facts of the store's history at rest, read off its record
  `histAtR`;
- `tornRR` (`RestartWI.tornR`, `WalKeepR.lean`): the store's saved torn fact;
- `recRR` (`RestartWI.recR`): a snapshot record's index and term; `sdAtR` (`RestartWI.sdAt`, `WalKeepR.lean`);
- `walWOR` (`RestartWI.WO`): the store open at the handle (the code's halves of the pin and the abstract state, the
  handle's `wal.restartOkL`, the area's share), at a pair the history at rest's newest;
- `readRR` (`RestartWI.readR`): the read-back, at its own pair, also the history at rest's newest (so `walR.toC.law`
  gets the two pairs equal from `histAtR_agree`, amendment 9).
`walKeepR_open` is `walR.open.spec`'s triple at these families, from `openWALFromSnapshot.wp_storeR`.

Defs tier: every callee spec, and the handle-step law, a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROpenBody

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open WalU (auxOf HandV)
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist)

section fams
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The code's handle on the restart store** (`ImgR.CodeW`'s realization at a restart; I-W): `walCodeRC` at the
WAL's incarnation. -/
def walCodeR (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) (sloc : Option GName)
    (QF : GName → w64 → IProp GF) (γw : GName) : IProp GF :=
  iprop(∃ i : Nat, walCodeRC ℓ γw cl nid sd sloc QF i)

/-- **`RestartWI.newestR`'s realization: `pair` is the newest valid pair of the store's history at rest** (I-W;
`recoverSnapshot`'s `newestSnapshotEntry`): read off the store's record `histAtR`. Persistent. -/
def newestRR (γw : GName) (pair : w64 × w64) : IProp GF :=
  iprop(∃ Hs0 : WalHist, histAtR γw Hs0 ∗ ⌜some pair = walNewestPair (walValidSnaps Hs0 0)⌝)

instance newestRR_persistent (γw : GName) (pair : w64 × w64) : Persistent (newestRR (GF := GF) γw pair) := by
  unfold newestRR; infer_instance

/-- **`RestartWI.snapsR`'s realization: the valid snapshot pairs of the store's history at rest are `l`** (I-W;
`wal.ValidSnapshotEntries`' records, the history read from its start). Persistent. -/
def snapsRR (γw : GName) (l : List (w64 × w64)) : IProp GF :=
  iprop(∃ Hs0 : WalHist, histAtR γw Hs0 ∗ ⌜walValidSnaps Hs0 0 = l⌝)

instance snapsRR_persistent (γw : GName) (l : List (w64 × w64)) : Persistent (snapsRR (GF := GF) γw l) := by
  unfold snapsRR; infer_instance

/-- The valid pairs read from the history's start hold the zero pair: never empty. -/
theorem walValidSnaps_zero_ne_nil (H : WalHist) : walValidSnaps H 0 ≠ [] := by
  unfold walValidSnaps; simp

/-- **`RestartWI.newestR_of_snaps` at the realization** (I-W): the newest of the history's valid pairs is the newest
valid pair; the empty case does not arise (the pairs start with the zero pair). -/
theorem newestRR_of_snaps (γw : GName) (l : List (w64 × w64)) (pair : w64 × w64)
    (h : (l ≠ [] ∧ some pair = walNewestPair l) ∨ (l = [] ∧ pair = (W64 0, W64 0))) :
    snapsRR (GF := GF) γw l ⊢ newestRR γw pair := by
  unfold snapsRR newestRR
  iintro ⟨%Hs0, #Hh, %hl⟩
  iexists Hs0
  iframe Hh
  ipureintro
  rcases h with ⟨-, h⟩ | ⟨h0, -⟩
  · rw [hl]; exact h
  · exact absurd (hl.trans h0) (walValidSnaps_zero_ne_nil Hs0)

/-- **`RestartWI.recR`'s realization: a snapshot record of the WAL at `p`, of index `i` and term `t`** (I-W;
`wal.ValidSnapshotEntries`' slice elements, `walSnapsAt`): `p` points to a frozen `walpb.Snapshot` whose getters
read `(i, t)`. Its validity (the pair among the history's valid pairs) is the slice's, stated once by `snapsRR` (or
`tornRR`) beside the records; the record itself names no store. Persistent. -/
def recRR (γw : GName) (p : Loc) (i t : w64) : IProp GF :=
  walSnapIdTerm p (i, t)

instance recRR_persistent (γw : GName) (p : Loc) (i t : w64) : Persistent (recRR (GF := GF) γw p i t) := by
  unfold recRR; infer_instance

/-- `RestartWI.sdAt`'s realization is the store's record `sdAtR` (persistent, `WalKeepR.lean`). -/
example (γw γd γf : GName) : Persistent (sdAtR (GF := GF) γw γd γf) := inferInstance

/-- **`RestartWI.WO`'s realization: the restart store open at the handle** (I-W, I-R, I-CU; `openWALFromSnapshot`'s
result, `bootstrap.go:848-889`), opened at the pair `p`, the newest valid pair of the store's history at rest
(amendment 9): the store's invariant and area, its record `histAtR`, the code's halves of the pin (at the handle's
tie) and of the abstract state (with the drop record, `wOfR … true`), the handle's `wal.restartOkL` at the member's
configuration `cfg`, the area's share `walAreaHeld`, the generic owner's persistent handle and the history and physical
length bounds needed for catch-up. -/
def walWOR (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) (sloc : Option GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName) (w : Loc) (p : w64 × w64) (md : Robust.WalMeta) : IProp GF :=
  iprop(∃ (a : WalA GF) (h : WalH GF) (σ : StorContents) (id cid : w64) (Hs0 : WalHist) (qp : Qp),
    ⌜h.toWalA = a ∧ h.md = md ∧ md = walMetaEnc id cid ∧ some p = walNewestPair (walValidSnaps Hs0 0)⌝ ∗
    storeInvR a γw cl nid sd sloc ∗ WalU.walAreaKeepU ℓ a ∗ histAtR γw Hs0 ∗
    ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
    walAbsU (GF := GF) γw (1 : Qp).half (wOfR h.md Hs0 true) ∗ wal.restartOkL cfg id cid w h σ Hs0 ∗
    walAreaHeld a qp ∗
    ∃ γs, histGsR γw γs ∗ walHistShLbK γs (walRestartHist Hs0) ∗ walHistInvK h γs (walAbsPartK γw h.md) ∗
      (letI := h.W; WalFs.walLenLb w h.dir h.γ.inc (walRestartHist Hs0).length))

/-- **`RestartWI.readR`'s realization: the read-back** (I-W, I-R; `ReadAll`'s results, `bootstrap.go:696-705`): the
hard state at `hp`, the entries in `esl`, the metadata record at `mp` of the files' ids, `ReadAll`'s fact at a state of
the files at rest (`storeFactsR`) and the read's pair `p`, the newest valid pair of the store's history at rest
(amendment 9: so `walR.toC.law` gets it equal to `walWOR`'s, `histAtR_agree`). -/
def readRR (γw : GName) (w hp : Loc) (esl : GoSlice) (mp : Loc) (md : Robust.WalMeta) : IProp GF :=
  iprop(∃ (Hs0 : WalHist) (p : w64 × w64) (id cid : w64) (σr : StorContents) (esL : List Loc),
    histAtR γw Hs0 ∗
    ⌜some p = walNewestPair (walValidSnaps Hs0 0) ∧ md = walMetaEnc id cid ∧
      ∃ d : WalDur, storeFactsR md Hs0 false d ∧ WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut p σr⌝ ∗
    mp ↦ snapshotMetadata.mk id cid ∗ walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗ WalFs.walEntsIn walSrvP esL σr.ents)

end fams

section open_
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- (I-W, I-S; WAL lead 78) **The open's side of the flag**: the code's side (`codeFlagR`) and its pin half at the closed
phase give, through the store, either the permit with the non-return witness absent (`nr = false`: the witness's lower
bound at the flag excludes the permit, `storeFlagR_lb_permit`), or the torn files (`walTornI` at the store's
incarnation: the lower bound makes the store's flag set, `storeFlagR_lb`). -/
theorem storeR_openFlag (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (i : Nat) (nr : Bool) :
    storeInvR a γw cl nid sd sloc -∗ ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) -∗
      codeFlagR γw -∗ (if nr then iprop(∃ γT γm : GName, tornNmR γw γT γm ∗ monoNatLbOwn γT 1) else iprop(True)) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(∃ bt : Bool, ⌜bt = true → nr = false⌝ ∗ if bt then permR γw else □ WalFs.walTornI a.dir i)) := by
  iintro #Hsi Hpin Hcf Hnr Hnc
  have hE : (↑walStoreRN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  imod (storeRest_elim a γw cl nid sd i) $$ Hpin Hi with ⟨Hpin, (Hb | #Hcr)⟩
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%w, %Hs1, %S0, %γsh, %Hcur, Hws, Hrep, #Hh1, Hct, Hs, #Hcert, #Hgs, H1, H2, HR, Hpend⟩
  iunfold storeCtR at Hct
  icases Hct with ⟨Hct, Hf⟩
  iunfold codeFlagR at Hcf
  icases Hcf with ⟨%γT, %γm, #Hnm, (Htk | #Hlb)⟩
  · -- the permit: the witness is absent
    cases nr
    case true =>
      isimp only [↓reduceIte] at Hnr
      icases Hnr with ⟨%γT', %γm', #Hnm', #Hlb'⟩
      ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hnm Hnm'
      obtain ⟨rfl, rfl⟩ := hnm
      iexfalso
      iapply storeFlagR_lb_permit a γw γT γm _ Hs1 Hcur $$ Hf Hnm Hlb' Htk
    imod Hclose $$ [Hws Hrep Hct Hf Hs H1 H2 HR Hpend] with -
    · inext; ileft
      iapply storeRest_intro a γw cl nid sd i w Hs1 S0 γsh Hcur
      iframe Hws Hrep Hs Hh1 Hcert Hgs H1 H2 HR Hpend
      iunfold storeCtR; iframe Hct Hf
    imodintro
    iframe Hnc Hpin
    iexists true
    isplitr
    · ipureintro; intro; rfl
    isimp only [↓reduceIte]
    iunfold permR; iexists γT, γm; iframe Hnm Htk
  · -- the lower bound: the store's flag is set, its incarnation torn
    icases storeFlagR_lb a γw γT γm _ Hs1 Hcur $$ Hf Hnm Hlb with ⟨Hf, -, #Ht⟩
    imod Hclose $$ [Hws Hrep Hct Hf Hs H1 H2 HR Hpend] with -
    · inext; ileft
      iapply storeRest_intro a γw cl nid sd i w Hs1 S0 γsh Hcur
      iframe Hws Hrep Hs Hh1 Hcert Hgs H1 H2 HR Hpend
      iunfold storeCtR; iframe Hct Hf
    imodintro
    iframe Hnc Hpin
    iexists false
    isplitr
    · ipureintro; intro h; cases h
    isimp only [Bool.false_eq_true, ↓reduceIte]
    imodintro; iexact Ht

/-- **`walR.open.spec` at the restart store** (I-W, I-R, I-CU; `bootstrap.go:848-889`): from the code's handle
`walCodeR` and the newest-or-torn fact (`newestRR`/`tornRR`), `openWALFromSnapshot` returns the store open at the
handle (`walWOR`) at the snapshot argument's pair, and the read-back (`readRR`). The code's handle gives the
witness at the closed phase (amendment 10); the torn record turns into `walTornI` at the store's area
(`tornRR_at`); `wp_storeR`'s post gives the rest, its pair the history at rest's newest (amendment 9). -/
theorem walKeepR_open
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hOpen : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    (hReadAll : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    (hClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hRepair : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.spec (GF := GF) walSrvMr)
    (hRepairH : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.specHeld (GF := GF))
    (hDrop : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    (hUnm : unmarshalWALMetadata.spec (GF := GF) (hG := hG))
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hℓ : ℓ.dir = cfg.DedicatedWALDir')
    (γw : GName) (sp : Loc) (dq : DFrac) (so : Option SnapC) (hnf : cfg.UnsafeNoFsync' = false) (nr : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapOptCC sp dq so ∗ walCodeR ℓ cl nid sd sloc QF γw ∗
        □ (newestRR γw (snapPairOf (so.map SnapC.model)) ∨ tornRR γw) ∗
        (if nr then iprop(∃ γT γm : GName, tornNmR γw γT γm ∗ monoNatLbOwn γT 1) else iprop(True)) }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
        ⌜sp' = sp⌝ ∗ ⌜nr = false⌝ ∗ snapOptCC sp dq so ∗ ∃ md : Robust.WalMeta,
        walWOR ℓ cl nid sd sloc cfg γw w (snapPairOf (so.map SnapC.model)) md ∗ readRR γw w hp esl mp md }} := by
  iintro %Φ ⟨#Hpkg, #Hzap, Hsnap, Hc, #Hor, Hnr⟩ HΦ
  iunfold walCodeR at Hc
  icases Hc with ⟨%i, Hc⟩
  iunfold walCodeRC at Hc
  icases Hc with ⟨%a, #Hsi, #Hak, Haf, Hpin, ⟨%Hs0, %md, Hwc, #Hh⟩, #Htr, -, Hcf⟩
  -- (WAL lead 78) the flag: the permit with no witness, or the torn files
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod storeR_openFlag a γw cl nid sd i nr $$ Hsi Hpin Hcf Hnr Hnc with ⟨Hnc, Hpin, %bt, %hbt, Hbt⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Haf
  icases Haf with ⟨%hpa, #Hao, -, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdℓ, hia, hca, -⟩ := hpa
  have hdir : a.dir = cfg.DedicatedWALDir' := hdℓ.trans hℓ
  have hdne : a.dir ≠ [] := by rw [hia.2]; simp
  have hpf : Fs.PathFits a.dir := ⟨by have := a.fits.1; omega, a.fits.2⟩
  -- the newest-or-torn fact over the files' facts
  ihave Hor' : |={⊤}=> □ (⌜∀ d : WalDur, storeFactsR md Hs0 false d →
      some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
      WalFs.walTornI a.dir i) $$ []
  · icases Hor with (Hn | Ht)
    · iunfold newestRR at Hn
      icases Hn with ⟨%Hs1, #Hh1, %hn⟩
      icases histAtR_agree γw _ _ $$ Hh Hh1 with %he
      subst he
      imodintro
      ileft
      ipureintro
      intro d hd
      obtain ⟨σ, id, cid, -, hfc, hcut, -⟩ := hd
      have e : walSrvHist d.H = Hs0 := by have := hfc.1; simpa using this
      rw [hcut, hn, ← e]
      unfold walSrvHist
      rw [walValidSnaps_map]
    · ihave Ht' := tornRR_at γw a i $$ Ht Htr
      imod Ht' with #Ht'
      imodintro
      iright
      iexact Ht'
  imod Hor' with #Hor'
  -- the call permission: half for the files (at the WAL directory's key), half for the area
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  icases WalFs.osCallPerm_halfSplit _ 1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  wp_apply (openWALFromSnapshot.wp_proofStoreR hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair hRepairH
      hDrop hUnm hStep a γw cl nid sd i md Hs0 cfg sp dq so 1 hnf hdir hdne hia hca hpf bt)
    $$ [Hsnap Htok Hcp1 Hpin Hwc Hpath Hres Hcp2 Hbt]
    as %w %hp %esl %sp' %mp ⟨%hsp', %hbt1, Hsnap, %hpair, ⟨Hcp, Hpath, Hres⟩, %id, %cid, %hmd, Hmp, %σr, %esL, Hhs,
      #Hsl, Hents, %hrd, ⟨%h, %σ, %id', %cid', %hh, Hpin, Hwc, Hok, #Hown⟩⟩
  · iframe Hzap Hsnap Hor' Hsi Hh
    isplitl [Htok Hcp1]
    · iunfold walFilesH; iframe Htok Hcp1
    isplitl [Hpin Hwc]
    · iunfold storeWtR; iframe Hpin
      have hw0 : wOfR md Hs0 false = walAbsOfHist md Hs0 Hs0.length := by unfold wOfR; simp
      rw [hw0]; iexact Hwc
    isplitl [Hao Hpath Hres Hcp2]
    · iunfold walAreaHeld
      iframe Hao Hpath Hres Hcp2
      ipureintro; exact ⟨hia, hca, hpf⟩
    iexact Hbt
  obtain ⟨ha, -, hmdh, hmd'⟩ := hh
  iapply HΦ
  isplitr
  · ipureintro; exact hsp'
  isplitr
  · ipureintro; exact hbt hbt1
  iframe Hsnap
  iexists md
  isplitl [Hpin Hwc Hok Hcp Hpath Hres]
  · iunfold walWOR
    iexists a, h, σ, id', cid', Hs0, (1 : Qp)
    isplitr
    · ipureintro; exact ⟨ha, hmdh, hmd', hpair⟩
    iframe Hsi Hak Hh Hpin Hok Hown
    isplitl [Hwc]
    · rw [hmdh]; iexact Hwc
    iunfold walAreaHeld
    iframe Hao Hcp Hpath Hres
    ipureintro; exact ⟨hia, hca, hpf⟩
  iunfold readRR
  iexists Hs0, (snapPairOf (so.map SnapC.model)), id, cid, σr, esL
  iframe Hh Hmp Hsl Hents
  isplitr
  · ipureintro; exact ⟨hpair, hmd, hrd⟩
  rw [show (walSrvP (GF := GF)).hsIn = walHsIn from rfl]
  iexact Hhs

end open_

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
