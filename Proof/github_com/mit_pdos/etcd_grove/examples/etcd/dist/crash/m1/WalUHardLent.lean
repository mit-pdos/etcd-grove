/- Lean-first (no Rocq counterpart).

**The torn first `Save`'s WAL files, lent out of the unborn WAL store** (G1, ledger W45 Addendum 11; I-W, I-F;
`bootstrap.go:89-111`). After `Unsaved` answered other than `(true, nil)` the store holds the WAL (`WalU.walHardU`: the
files stay in `storeInv`, so the store's crash rebuilds the next generation from them), and the `haveWAL` path's calls
read them: `bootstrapBackend(cfg, true)`'s `ValidSnapshotEntries` and `bootstrapWALFromSnapshot`'s `Open`/`ReadAll`/
`Repair`. Their lent forms take rows lent at a namespace (`srvFilesLent`); here the WalU store lends them, the twin of
`Robust.walStoreLentF`/`walTRows` (`robust/WalFreshTorn.lean`):

- `hardWt`/`hardRows`/`hardRowsP`: code's witness (the pin's and the handed bit's halves), the rows (the store's core,
  its not-lent token and the witness), nothing persistent; the phase unused;
- `walTornRun_unl`, `walRunRep_unl`, `hardRows_unl`: the lens `walRowUnl` at `walNoWriteD` (every arm of the running
  store at a pinned present WAL, the torn and hard-stop arms included, holds a WAL that wrote nothing; only `unl` moves);
- `hardLent`: the store at `walStoreUN` lends the rows;
- `walHardU_lend`: **the bridge** (agy-1's gap 6, #92 7672444499): `walHardU` gives the code-held files
  (`walFilesH a ∗ walAreaHeld a 1`), the witness and the lent rows, with the pin's witness (`walTornI ∨ walDecStopI`),
  and takes them back;
- `walU_openHard`: `bootstrapWALFromSnapshot` at `walHardBU` does not return: the torn arm proved
  (`bootstrapWALFromSnapshot.wp_proofTornLentG` over the lent rows), the hard-stop arm the open law `openHardStop.law`
  (`walHardStopBU`; its producer a lent `wp_hardLentG`, T1's).

Defs tier: every callee spec is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHard
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section lens
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W) **A WAL that wrote nothing has monotone commits**: its only operations are `Save`s of nothing
(`walZeroB`), whose hard states are empty. -/
theorem walCommitMono_of_noWrite {d : WalDur} (h : walNoWriteD d) : walCommitMono (d.H.map WalOpG.toM) := by
  intro j hj
  have hj' : j < d.H.length := by simpa using hj
  have hz : WalFs.walZeroB d.H[j] = true := by
    have h1 := h.1
    unfold WalFs.walNzH at h1
    have h2 := List.filter_eq_nil_iff.mp h1 d.H[j] (List.getElem_mem hj')
    simpa using h2
  obtain ⟨o, ho⟩ : ∃ o, d.H[j] = o := ⟨_, rfl⟩
  rw [ho] at hz
  simp only [List.getElem_map, ho]
  cases o with
  | save hs es =>
    simp [WalFs.walZeroB] at hz
    exact Or.inl hz.2
  | snap m al => simp [WalFs.walZeroB] at hz
  | drop hs => simp [WalFs.walZeroB] at hz

/-- (I-W) **The torn blank WAL's files read no `unl`** (`walTornRun_view` with the files back at any `unl`). -/
theorem walTornRun_unl (a : WalA GF) (i : Nat) (x : Option (List w8)) (md : List w8) :
    walTornRun a i x md ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ ⌜walNoWriteD d⌝ ∗
        ∀ u : Nat, WalFs.walDiskAtI a.dir i { d with unl := u } -∗ walTornRun a i x md)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro HT
  iunfold walTornRun at HT
  icases HT with ⟨%σ, %id, %cid, %hmd, (⟨%hx, HZ⟩ | HN), #Hlo⟩
  · iunfold Robust.walFilesZ at HZ
    icases HZ with ⟨%Hs, HK, %hz⟩
    iunfold walFilesK at HK
    icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    have hnz : WalFs.walNzH d.H = [] :=
      Robust.walNzH_of_srvHist (by rw [hf.1.1]; exact hz)
    iexists d
    iframe Hd
    isplitr
    · ipureintro
      exact ⟨hnz, hf.2.1, ⟨id, cid, hf.1.2.2.2.2.2.1⟩, hf.1.2.2.2.2.2.2.1, hf.2.2⟩
    iintro %u Hd
    iunfold walTornRun
    iexists σ, id, cid
    iframe Hlo
    isplitr
    · ipureintro; exact hmd
    ileft
    isplitr
    · ipureintro; exact hx
    iunfold Robust.walFilesZ
    iexists Hs
    isplitl
    · iunfold walFilesK
      iexists ({ d with unl := u } : WalDur)
      iframe Hd Hn Hsy
      ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact hf
    ipureintro; exact hz
  · iunfold Robust.walFilesKN at HN
    icases HN with ⟨%d, %Hs, Hd, #Hn, #Hsy, %hf⟩
    have hnz : WalFs.walNzH d.H = [] :=
      Robust.walNzH_of_srvHist (by rw [hf.1.1]; exact hf.2.2.2.2)
    iexists d
    iframe Hd
    isplitr
    · ipureintro
      exact ⟨hnz, hf.2.1, ⟨id, cid, hf.1.2.2.2.2.2.1⟩, hf.1.2.2.2.2.2.2.1, hf.2.2.1⟩
    iintro %u Hd
    iunfold walTornRun
    iexists σ, id, cid
    iframe Hlo
    isplitr
    · ipureintro; exact hmd
    iright
    iunfold Robust.walFilesKN
    iexists ({ d with unl := u } : WalDur), Hs
    iframe Hd Hn Hsy
    ipureintro; exact hf

/-- (I-W) **The running store at a pinned present WAL reads no `unl`**: every arm (clean, torn, the unnamed one a
dirty `Discard` left) holds the directory's WAL at the pinned incarnation, which wrote nothing (`walNoWriteD`); the
representation back with the WAL at any `unl`. -/
theorem walRunRep_unl (a : WalA GF) (i : Nat) (x : Option (List w8)) (w : Perennial.EtcdGrove.Robust.WalAbs) :
    walRunRep a i true (none : HandV) x w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ ⌜walNoWriteD d⌝ ∗
        ∀ u : Nat, WalFs.walDiskAtI a.dir i { d with unl := u } -∗ walRunRep a i true (none : HandV) x w)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRunRep]
    iintro ⟨%o, Hd, %ho, Hcl⟩
    obtain ⟨hnw, hs, hx⟩ := ho
    rcases o with _ | d
    · exact absurd hs (by simp)
    iexists d
    isplitl [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    isplitr
    · ipureintro; exact hnw d rfl
    iintro %u Hd
    iunfold WalFs.walDiskAtI at Hd
    iexists (some ({ d with unl := u } : WalDur))
    iframe Hd
    isplitr
    · ipureintro
      refine ⟨fun d' h => ?_, rfl, fun md h => ?_⟩
      · cases h; exact hnw d rfl
      · obtain ⟨d', h1, h2⟩ := hx md h
        cases h1
        exact ⟨_, rfl, h2⟩
    icases Hcl with (%hn | ⟨#Hc, #Hz, %hs'⟩ | ⟨%hu, #Hlo⟩)
    · cases hn
    · iright; ileft; iframe Hc Hz; ipureintro; intro d' h; cases h; exact hs' d rfl
    · iright; iright; iframe Hlo; ipureintro; exact ⟨hu.1, fun d' h => by cases h; exact hu.2 d rfl⟩
  · simp only [walRunRep]
    iintro ⟨%hm, (⟨-, (⟨%d, Hd, #Hcl, #Hn, %hd⟩ | HT)⟩ | ⟨%h, %hc, -⟩)⟩
    · iexists d
      iframe Hd
      isplitr
      · ipureintro; exact hd.1.toW
      iintro %u Hd
      isplitr
      · ipureintro; exact hm
      ileft
      isplitr
      · ipureintro; trivial
      ileft
      iexists ({ d with unl := u } : WalDur)
      iframe Hd Hcl Hn
      ipureintro; exact hd
    · icases walTornRun_unl a i x md $$ HT with ⟨%d, Hd, %hd, Hback⟩
      iexists d
      iframe Hd
      isplitr
      · ipureintro; exact hd
      iintro %u Hd
      isplitr
      · ipureintro; exact hm
      ileft
      isplitr
      · ipureintro; trivial
      iright
      iapply Hback
      iexact Hd
    · cases hc
  · simp only [walRunRep]
    iintro H; iexfalso; iexact H

/-- (I-W) **Code's witness at a pinned present WAL** (the lent rows' `Wt`; the phase unused): the pin's half at
`(i, true, m, x)` and the handed bit's half at `none`, as `walHardU` holds them. -/
def hardWt (γw : GName) (i : Nat) (m : Bool) (x : Option (List w8)) (_o : WalPh) : IProp GF :=
  iprop(ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
    ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))

/-- (I-W) **The lent rows**: the store's core and not-lent token (`storeBody`'s first arm) with code's witness. -/
def hardRows (a : WalA GF) (γw : GName) (i : Nat) (m : Bool) (x : Option (List w8)) (o : WalPh) : IProp GF :=
  iprop(storeCore a γw ∗ lendArm γw ∗ hardWt γw i m x o)

/-- (I-W) **The lent rows' persistent part**: none. -/
def hardRowsP (_o : WalPh) : IProp GF := iprop(⌜True⌝)

/-- (I-W) **The lent rows read no `unl`** (`walRowUnl` at `walNoWriteD`): the witness pins the core's
representation at `(i, true, _, x)`, not handed (`walRunRep_unl`). -/
theorem hardRows_unl (a : WalA GF) (γw : GName) (i : Nat) (m : Bool) (x : Option (List w8)) (o : WalPh) :
    walRowUnl (hardRows a γw i m x) a i walNoWriteD o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl
  iintro HT
  iunfold hardRows at HT
  icases HT with ⟨Hb, Hl, Hw⟩
  iunfold hardWt at Hw
  icases Hw with ⟨Hpin, Hhd⟩
  iunfold storeCore at Hb
  icases Hb with ⟨%w, %i', %p', %c, %x', Hab, Hrep, Hct, Hs, Hc, %hc⟩
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ Hpin Hs with %he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hm, rfl⟩ := he
  subst hm
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hhd Hc with %he
  subst he
  icases walRunRep_unl a i x w $$ Hrep with ⟨%d, Hd, %hd, Hback⟩
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  iintro %u Hd
  ihave Hrep := Hback $$ %u Hd
  iunfold hardRows
  iframe Hl
  isplitr [Hpin Hhd]
  · iunfold storeCore
    iexists w, i, true, (none : HandV), x
    iframe Hab Hrep Hct Hs Hc
    ipureintro; exact hc
  iunfold hardWt
  iframe Hpin Hhd

/-- (I-W) **The store lends the rows** at `walStoreUN` (`srvFilesLent`): opening its invariant at code's witness gives
its core and not-lent token (the crashed arm refuted by `notCrashed`, the lent arm by the handed bit's `none`); the
take-back closes it. -/
theorem hardLent (a : WalA GF) (γw : GName) (i : Nat) (m : Bool) (x : Option (List w8)) :
    storeInv a γw ⊢ srvFilesLent walStoreUN (hardWt (GF := GF) γw i m x) (hardRows a γw i m x) hardRowsP := by
  iintro #Hsi
  unfold srvFilesLent
  iintro !> %E %o %hE Hw Hnc
  iunfold storeInv at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with (⟨Hb, Hl⟩ | ⟨HL, -⟩)
  rotate_left
  · iunfold hardWt at Hw
    icases Hw with ⟨-, Hhd⟩
    iexfalso; iapply storeLent_none _ _ $$ HL Hhd
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  isplitl [Hb Hl Hw]
  · iunfold hardRows
    iframe Hb Hl Hw
  isplitr [Hclose]
  · iunfold hardRowsP
    inext
    imodintro
    ipureintro; trivial
  iintro %o' %ho HT -
  iunfold hardRows at HT
  icases HT with ⟨Hb, Hl, Hw⟩
  imod Hclose $$ [Hb Hl] with -
  · inext; ileft
    iunfold storeBody; ileft
    iframe Hb Hl
  imodintro
  iunfold hardWt at Hw
  iunfold hardWt
  iexact Hw

/-- (I-W, I-F) **The bridge: `walHardU` lends the WAL's files** (agy-1's gap 6, #92 7672444499; the twin of
`Robust.walStoreLentF`): the area `a` and the pin `(i, true, m, x)`; the code-held files (`walFilesH a`, the lock token
and the WAL directory's half call permission) and the area's per-call rows (`walAreaHeld a 1`), code's witness at
`.handle` (`hardWt`), the rows lent at `walStoreUN` (`hardLent`; their lens `hardRows_unl`), the pin's witness (a torn
record or a hard stop, persistent); and `walHardU` back from the files, the rows and the witness at any phase. -/
theorem walHardU_lend (ℓ : WalLoc) (γw : GName) :
    walHardU ℓ γw ⊢ ∃ (a : WalA GF) (i : Nat) (m : Bool) (x : Option (List w8)),
      ⌜ℓ.ok a ∧ (letI := a.ext; Fs.FsNoErr)⌝ ∗ walFilesH a ∗ walAreaHeld a 1 ∗ hardWt (GF := GF) γw i m x .handle ∗
      srvFilesLent walStoreUN (hardWt (GF := GF) γw i m x) (hardRows a γw i m x) hardRowsP ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walTornI a.dir i ∨ WalFs.walDecStopI a.dir i)) ∗
      (walFilesH a -∗ walAreaHeld a 1 -∗ ∀ o : WalPh, hardWt (GF := GF) γw i m x o -∗ walHardU ℓ γw) := by
  iintro Hh
  iunfold walHardU at Hh
  icases Hh with ⟨%a, %i, %m, %x, %hp, #Hsi, #Hai, Hak, Hpin, Hhd, #Hwit, #Hlo⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  icases Robust.walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, Hakb⟩
  ihave #Hlent := hardLent a γw i m x $$ Hsi
  iexists a, i, m, x
  isplitr
  · ipureintro; exact hp
  iframe Hfh Hheld Hlent Hwit
  isplitl [Hpin Hhd]
  · iunfold hardWt
    iframe Hpin Hhd
  iintro Hfh Hheld %o Hw
  iunfold hardWt at Hw
  icases Hw with ⟨Hpin, Hhd⟩
  ihave Hak := Hakb $$ Hfh Hheld
  iunfold walHardU
  iexists a, i, m, x
  iframe Hsi Hai Hak Hpin Hhd Hwit Hlo
  ipureintro; exact hp

end lens

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W, I-F) **`walHardU` at a hard stop**: the store as `walHardU` holds it, the pin's witness the hard stop
(`walDecStopI`). -/
def walHardStopU (ℓ : WalLoc) (γw : GName) : IProp GF :=
  iprop(∃ (a : WalA GF) (i : Nat) (m : Bool) (x : Option (List w8)), ⌜ℓ.ok a ∧ (letI := a.ext; Fs.FsNoErr)⌝ ∗
    storeInv a γw ∗ Robust.walAreaInv a ∗ walAreaFreshAK a ℓ.dir ∗ ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
    ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walDecStopI a.dir i)))

/-- (I-W, I-F) **`walHardBU` at a hard stop** (`walHardStopU` with `bootstrapBackend`'s record, as `walHardBU`). -/
def walHardStopBU (ℓ : WalLoc) (γw : GName) (bkl : Loc) : IProp GF :=
  iprop(walHardStopU ℓ γw ∗ ∃ (bdq : DFrac) (bb : go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend)
    (sdq : DFrac) (so : Option SnapC), bkl ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗
    ⌜snapPairOf (so.map SnapC.model) = (W64 0, W64 0)⌝)

/-- (I-W, I-F) **OPEN LAW (a hypothesis, never an axiom; T1's): `bootstrapWALFromSnapshot` at a hard stop does not
return** (`bootstrap.go:111`, `:861-869`): `ReadAll` fails at the hard stop and the call `Fatal`s, also after `Repair`
(which returns `false` there, `wal.Repair.spec`'s `hard`). Its producer is a lent `bootstrapWALFromSnapshot.wp_hardLentG`
(the twin of `wp_proofTornLentG` at `ReadAll`'s and `Repair`'s `hard := true`, over `hardLent`). Missing for it:
`WAL.ReadAll.spec`'s update asks, also at `hard`, for the newest snapshot pair `s` or a torn record, and `walHardBU`'s
snapshot `so` is unrelated to the WAL's (`walNoWriteD`'s newest pair is `(0, 0)`); either the record states
`snapPairOf so = (0, 0)` (`walU.backendHard.spec`'s, Data/K1) or `ReadAll.spec` drops the premise at `hard`. -/
abbrev openHardStop.law (ℓ : WalLoc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  cfg.DedicatedWALDir' = ℓ.dir → cfg.UnsafeNoFsync' = false →
  ∀ (γw : GName) (bkl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      walHardStopBU ℓ γw bkl }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
  {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }}

end stop

section hard
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- (I-W, I-F) **`bootstrapWALFromSnapshot(cfg, bkl)` at a torn first `Save` does not return** (`walU.openHard.spec`'s
core; `bootstrap.go:111`): at a torn record, `wp_proofTornLentG` over the store's lent rows (`hardLent`, the lens
`hardRows_unl` at `walNoWriteD`, monotone by `walCommitMono_of_noWrite`; the newest-pair premise from the torn
record); at a hard stop, the open law `openHardStop.law`. -/
theorem walU_openHard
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
    (ℓ : WalLoc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdir : cfg.DedicatedWALDir' = ℓ.dir)
    (hU : cfg.UnsafeNoFsync' = false) (hStop : openHardStop.law (GF := GF) ℓ cfg) (γw : GName) (bkl : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        walHardBU ℓ γw bkl }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, Hh⟩ HΦ
  iunfold walHardBU at Hh
  icases Hh with ⟨Hh, Hbk⟩
  iunfold walHardU at Hh
  icases Hh with ⟨%a, %i, %m, %x, %hp, #Hsi, #Hai, Hak, Hpin, Hhd, #Hwit, #Hlo⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  icases Hwit with (#Ht | #Hds)
  rotate_left
  · -- the hard stop: the open law
    wp_apply (hStop hdir hU γw bkl) $$ [Hak Hpin Hhd Hbk] as %bw %err Hf
    · try iframe Hpkg
      try iframe Hlg
      iunfold walHardStopBU
      iframe Hbk
      iunfold walHardStopU
      iexists a, i, m, x
      iframe Hsi Hai Hak Hpin Hhd Hds
      ipureintro; exact hp
    iexfalso
    iexact Hf
  -- the torn record: `wp_proofTornLentG` over the lent rows
  have hd : a.dir = ℓ.dir := hp.1.1
  have hD : a.dir = cfg.DedicatedWALDir' := hd.trans hdir.symm
  icases Robust.walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, -⟩
  icases walAreaHeld_facts a 1 $$ Hheld with ⟨Hheld, %hfa⟩
  obtain ⟨hia, hca, hP⟩ := hfa
  have hN : a.dir ≠ [] := by
    obtain ⟨-, hd'⟩ := hia
    intro h
    rw [hd'] at h
    first
      | simp at h
      | (have := congrArg List.length h; simp at this)
  ihave #Hlent := hardLent a γw i m x $$ Hsi
  ihave Hw : hardWt (GF := GF) γw i m x .handle $$ [Hpin Hhd]
  · iunfold hardWt
    iframe Hpin Hhd
  icases Hbk with ⟨%bdq, %bb, %sdq, %so, Hbp, Hsnap, -⟩
  wp_apply (EtcdGrove.bootstrapWALFromSnapshot.wp_proofTornLentG hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose
      hRepair hRepairH hDrop hUnm
      walStoreUN (hardWt (GF := GF) γw i m x) (hardRows a γw i m x) hardRowsP
      iprop(srvFilesLent walStoreUN (hardWt (GF := GF) γw i m x) (hardRows a γw i m x) hardRowsP ∗
        WalFs.walTornI a.dir i)
      a (W64 0) (W64 0) i walNoWriteD .handle
      (by iintro ⟨#H, -⟩; iexact H)
      (fun _ h => walCommitMono_of_noWrite h)
      (hardRows_unl a γw i m x .handle)
      (by iintro ⟨-, #H⟩; iexact H)
      cfg bkl bdq bb sdq so 1 walStoreUN_sub_walAuMask hU hD hN hia hca hP)
    $$ [Hbp Hsnap Hfh Hw Hheld] as %bw %err Hf
  · iframe; iframe #
    try (iintro !>; iright; iexact Ht)
  iexfalso
  iexact Hf

end hard


end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
