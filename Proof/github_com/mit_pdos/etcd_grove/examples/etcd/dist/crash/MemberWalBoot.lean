/- Lean-first (no Rocq counterpart).

# The WAL area's crash boot at a first start's crash (B4 S19, 2026-12-04)

`notes/etcd-crash-b4.md` (F0, the WAL half): `memberWal_crash` (`MemberCrash.lean`) drops the new generation's area
resources, since the restart case needs only the files. A crash inside a member's first start needs them: the next
boot's `bootstrap` takes `wal.bootResLeftD`'s WAL area at the new generation. `memberWal_crashBoot` keeps them:
`walInv_crash`, then the tree's crash (`crashRest_treeS'`: the new generation's shared mode, every directory's whole
claim, every root's call permission), then the area's crash boot (`walBootCrash`, with `bootFo_of` from the crash's
facts). `memberWalArea_left` (`WalNoSaveCrash.lean`) turns its outputs, with the slot's row, into the three-case form.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.BootCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalNoSaveCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataLeftCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace memberCrash

open Iris Iris.BI Iris.ProofMode Fs

section walBoot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} {G : GooseGlobalGS HasLC.hasLC GF}
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL area's crash boot** (B4 S19): `memberWal_crash` keeping the new generation's area. From `srvWalKeep` at
the old generation `L`, its `crashed`, the new generation's `osInv` and the crash rest (premise `Q` giving W1, the
files `D` taken before, none under the area): a new generation `W'` of the WAL's names with the crash view, its lock
and crash tokens, the area's invariant and resources at `W'` (`walBootCrash`), the area root's claim on its other
names and every directory's whole claim but the area's (`bootRest`), the new generation's shared mode, every root's
call permission, and the crash rest with the area's files taken, switched (`crashRest_treeS'`). -/
theorem memberWal_crashBoot (L L' : GooseLocalGS GF) (h : WalH GF) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i) (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (D' : List Fs.Ino),
        WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗ WalFs.walCrashTok (W := W') ∗
        WalFs.walAreaOk (L := etcd_dist.atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r ∗
        WalFs.walAreaRes (L := etcd_dist.atCtx L') (W := W') h.jr ∗
        Fs.osNames (L := etcd_dist.atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
          Fs.osNames (L := etcd_dist.atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        Fs.osSharedInv (L := etcd_dist.atCtx L') h.R ∗ Fs.osAboveInv (L := etcd_dist.atCtx L') ∗
        Fs.osCallPerms (L := etcd_dist.atCtx L') h.R ∗
        ⌜W'.roots = h.R ∧ Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now h.jr i⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          (D' ++ D) true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk Hcr #Hos Hrest
  iunfold srvWalKeep at Hk
  icases Hk with ⟨Hinv, Hct, #Hsh⟩
  imod Fs.osSharedInv_rootsOk (L := etcd_dist.atCtx L) h.R (E := E) hE' $$ Hsh with %hRok
  imod WalFs.walInv_crash walCodec walCodec_ok walSrvMr Q hQ ⟨G.gooseAllG⟩ (etcd_dist.atCtx L)
    (etcd_dist.atCtx L') h.W h.R h.jr h.r V' D hD E hE hE' $$
    Hinv Hcr Hct Hsh Hrest with ⟨%W', %s', %D', Hcw, %hp, Hst, -, Hu, Hct', Hbf, Hrest⟩
  obtain ⟨hWR, -, -, hbd, hdr, hwf, hx, hfr, hD'⟩ := hp
  imod Fs.crashRest_treeS' Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') (D' ++ D) V' h.R E hE' $$ Hsh Hrest
    with ⟨%hV2, Hsh', Hrest⟩
  iunfold Fs.osShared at Hsh'
  icases Hsh' with ⟨#Hsh1, #Hab, Hperms, -, Hall⟩
  imod WalFs.walBootCrash walCodec walCodec_ok walSrvMr (etcd_dist.atCtx L') W' h.R h.jr h.r s' V' hV2 hRok hr hwf
    hbd hdr (WalFs.bootFo_of hx hfr) hrb henc hWR E hE' $$ Hos Hsh1 Hab Hst Hbf Hall with ⟨Hok, Hres, Hjr, Hrest'⟩
  imodintro
  iexists W', D'
  iframe Hcw Hu Hct' Hok Hres Hjr Hrest' Hsh1 Hab Hperms Hrest
  ipureintro; exact ⟨hWR, hwf, hV2, hD'⟩

/-- (B4 S20) **The WAL directory's call key is the area root's**: the directory `r/wal` is under the root `r`. -/
theorem walDir_callKey (R : Fs.Roots) (r dir : GoString) (jr : Fs.Ino) (hR : Fs.RootsOk R) (hr : (r, jr) ∈ R)
    (hia : WalFs.InArea r dir go!"wal") : Fs.callKey R dir = Fs.callKey R r := by
  have hu : IsUnder r dir := by
    right
    obtain ⟨-, hd⟩ := hia
    refine ⟨go!"wal", ?_⟩
    rw [hd]; simp [slashB, List.append_assoc]
  rw [Fs.callKey_eq (rj := (r, jr)) hR hr hu, Fs.callKey_eq (rj := (r, jr)) hR hr (.inl rfl)]

/-- (B4 S20) **The slot's WAL row does not depend on the generation's local state**. -/
theorem walNoSaveF_gen (L L' : GooseLocalGS GF) (h : WalH GF) (blank : Bool) :
    walNoSaveF (hG := ⟨G, L⟩) h blank = walNoSaveF (hG := ⟨G, L'⟩) h blank := by
  unfold walNoSaveF walNoSaveF0 walNoSaveF1 walLentF walLentI
  rw [walHistH_genEq (G := G) L L' h [] true]

/-- (B4 S20, 2026-12-04) **The WAL area at a first start's crash, in `wal.bootResLeftD`'s three-case form**:
`memberWal_crashBoot` joined with `memberWalArea_left`. From the slot's `srvWalKeep` and WAL row `walNoSaveF h blank`
at the old generation `L`, its `crashed`, the new generation's `osInv` and the crash rest: at a new generation `W'` of
the WAL's names, (A) at `blank = false` the area fresh, (B) at `blank = true` the area holding a blank named WAL, or
(C) at `blank = false` the area holding a blank WAL whose name may not be durable, all at `L'`; and back, the area root's
claim on its other names, every directory's whole claim but the area's, the new generation's shared mode, the call
permissions of every root but the area's, and the crash rest with the area's files taken, switched. The never-torn
wand is the row's clean token across the crash (`memberFirst_walCrash`; `hNT`, 2026-12-05: was the named hypothesis
`walNotTornBoot.law`). -/
theorem memberWal_crashLeft (L L' : GooseLocalGS GF) (h : WalH GF) (blank : Bool) (dir : GoString)
    (hp : h.dir = dir ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i) (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E) (hEl : ↑walLentN ⊆ E) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h -∗ walNoSaveF (hG := ⟨G, etcd_dist.atCtx L⟩) h blank -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (D' : List Fs.Ino),
        ((⌜blank = false⌝ ∗ walAreaFreshA (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dir ∗
            Robust.walPreOk (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' }) ∨
          (⌜blank = true⌝ ∗ walAreaBlankA (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dir) ∨
          (⌜blank = false⌝ ∗ walAreaUnnamedA (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dir)) ∗
        Fs.osNames (L := etcd_dist.atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
          Fs.osNames (L := etcd_dist.atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        Fs.osSharedInv (L := etcd_dist.atCtx L') h.R ∗ Fs.osAboveInv (L := etcd_dist.atCtx L') ∗
        ([∗map] r' ↦ _u ∈ GMap.delete h.r (GMap.delete [] (Fs.permMap h.R)),
          Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) ∗
        ⌜W'.roots = h.R ∧ Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now h.jr i⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          (D' ++ D) true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk Hrow Hcr #Hos Hrest
  imod memberWal_crashBoot L L' h Q hQ V' D hD hr hrb henc E hE hE' $$ Hk Hcr Hos Hrest
    with ⟨%W', %D', Hcw, Hu, Hct, Hok, Hres, Hjr, Hall, #Hsh, #Hab, Hperms, %hfs, Hrest⟩
  imod Fs.osSharedInv_rootsOk (L := etcd_dist.atCtx L') h.R (E := E) hE' $$ Hsh with %hRok
  imod Fs.osPathS_root (L := etcd_dist.atCtx L') h.R h.r h.jr (DFrac.own 1) hr hE' $$ Hsh with Hp
  icases Fs.osCallPerms_root (L := etcd_dist.atCtx L') h.R h.r h.jr hRok hr $$ Hperms with ⟨Hcp, Hperms⟩
  have hkey := walDir_callKey h.R h.r h.dir h.jr hRok hr hp.2.1
  irevert Hrow; rw [walNoSaveF_gen (etcd_dist.atCtx L) (etcd_dist.atCtx L') h blank]; iintro Hrow
  imod memberWalArea_left (hG := ⟨G, etcd_dist.atCtx L'⟩) h W' blank dir hp hkey hEl $$
    [Hcw Hrow Hok Hp Hres Hcp Hu Hct] with Hleft
  · iframe Hcw Hrow Hok Hp Hres Hcp Hu Hct
  imodintro
  iexists W', D'
  iframe Hleft Hjr Hall Hsh Hab Hperms Hrest
  ipureintro; exact hfs

/-- (hF0e S3b, 2026-12-07) **`memberWal_crashLeft` over a row `Rw` that crashes to the WAL directory's leftovers**
(`hRw`: at the new generation's WAL names, the area root's durability and `walRowLeft`), in place of the slot's
`walNoSaveF`: a first start's slot after `newRaftNode` borrows the empty history from raft's durability invariant. -/
theorem memberWal_crashLeftR (L L' : GooseLocalGS GF) (h : WalH GF) (blank : Bool) (dir : GoString)
    (Rw Po : IProp GF)
    (hp : h.dir = dir ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i) (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E)
    (hRw : ∀ W' : WalFs.WalGS GF, letI := h.ext; letI := h.semOk; letI := h.has;
      ⊢ WalFs.walCrashWal h.W W' -∗ Rw ={E}=∗
        WalFs.dirDurable (W := W') h.r ∗ walRowLeft h W' blank ∗ Po) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h -∗ Rw -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (D' : List Fs.Ino),
        ((⌜blank = false⌝ ∗ walAreaFreshA (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dir ∗
            Robust.walPreOk (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' }) ∨
          (⌜blank = true⌝ ∗ walAreaBlankA (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dir) ∨
          (⌜blank = false⌝ ∗ walAreaUnnamedA (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dir)) ∗
        Fs.osNames (L := etcd_dist.atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
          Fs.osNames (L := etcd_dist.atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        Fs.osSharedInv (L := etcd_dist.atCtx L') h.R ∗ Fs.osAboveInv (L := etcd_dist.atCtx L') ∗
        ([∗map] r' ↦ _u ∈ GMap.delete h.r (GMap.delete [] (Fs.permMap h.R)),
          Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) ∗
        ⌜W'.roots = h.R ∧ Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now h.jr i⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          (D' ++ D) true V' ∗ Po := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk Hrow Hcr #Hos Hrest
  imod memberWal_crashBoot L L' h Q hQ V' D hD hr hrb henc E hE hE' $$ Hk Hcr Hos Hrest
    with ⟨%W', %D', Hcw, Hu, Hct, Hok, Hres, Hjr, Hall, #Hsh, #Hab, Hperms, %hfs, Hrest⟩
  imod Fs.osSharedInv_rootsOk (L := etcd_dist.atCtx L') h.R (E := E) hE' $$ Hsh with %hRok
  imod Fs.osPathS_root (L := etcd_dist.atCtx L') h.R h.r h.jr (DFrac.own 1) hr hE' $$ Hsh with Hp
  icases Fs.osCallPerms_root (L := etcd_dist.atCtx L') h.R h.r h.jr hRok hr $$ Hperms with ⟨Hcp, Hperms⟩
  have hkey := walDir_callKey h.R h.r h.dir h.jr hRok hr hp.2.1
  imod hRw W' $$ Hcw Hrow with ⟨#Hdur, Hrow, HPo⟩
  ihave Hleft := memberWalArea_leftC (hG := ⟨G, etcd_dist.atCtx L'⟩) h W' blank dir hp hkey $$
    [Hdur Hrow Hok Hp Hres Hcp Hu Hct]
  · iframe Hdur Hrow Hok Hp Hres Hcp Hu Hct
  imodintro
  iexists W', D'
  iframe Hleft Hjr Hall Hsh Hab Hperms Hrest HPo
  ipureintro; exact hfs

variable [go.BasicIntoValInj] in
/-- (hF0e S3, 2026-12-06) **The data directory at a first start's crash, at either backend flag**
(`memberData_crashLeft` generalized): the slot's data row at the backend flag `e` and the `db` row `P` beside it, whose
step `hstep` gives the name `db` at the new generation (`DbStep`, at the row's `dataDbRow e` and `P`). The files taken
before: each the WAL area's, or (the backend's crash) no probe and, before the move, nothing at all. -/
theorem memberData_crashLeftG (L L' : GooseLocalGS GF) (h : WalH GF) (W' : WalFs.WalGS GF) (dd : GoString)
    (blank e : Bool) (γc γo γk γdr : GName) (P : IProp GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) (D' D : List Fs.Ino)
    (E : CoPset) (hE' : ↑Fs.osShN ⊆ E) (hr : (h.r, h.jr) ∈ h.R)
    (hfs : Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D' ++ D, WalFs.InAreaDir V'.now h.jr i ∨
      ∀ j b, (b ≠ go!"db" ∨ e = false) → V'.now.entry j b ≠ some (.file i))
    (hstep : letI := h.ext; letI := h.semOk; letI := h.has;
      ∀ (jd : Fs.Ino) (ms : DataSub) (n : Nat) (Dd : bbolt.Data), (dd, jd) ∈ h.R → Fs.RootsOk h.R →
        DbStep (G := G) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') V' E jd ms n e blank
          iprop(dataDbRow (hG := ⟨G, etcd_dist.atCtx L⟩) e ms n blank Dd γc γo γk ∗ P) (D' ++ D)) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ dataKeepF (hG := ⟨G, etcd_dist.atCtx L⟩) h dd blank e γc γo γk γdr -∗ P -∗
      Fs.osSharedInv (L := etcd_dist.atCtx L) h.R -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗ Fs.osSharedInv (L := etcd_dist.atCtx L') h.R -∗
      Fs.osAboveInv (L := etcd_dist.atCtx L') -∗
      ([∗map] r' ↦ _u ∈ GMap.delete h.r (GMap.delete [] (Fs.permMap h.R)),
        Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) -∗
      ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
        Fs.osNames (L := etcd_dist.atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        (D' ++ D) true V' ={E}=∗
      ∃ D1 : List Fs.Ino,
        dataAreaLeftA0 (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dd blank ∗
        ([∗map] r' ↦ _u ∈ GMap.delete dd (GMap.delete h.r (GMap.delete [] (Fs.permMap h.R))),
          Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          (D1 ++ (D' ++ D)) true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk HP #Hsi #Hos #Hsh #Hab Hperms Hall Hr
  iunfold dataKeepF at Hk
  icases Hk with ⟨%jd, %hd, %ms, %n, %Dd, %hp, Hd, Hsub, #Hlb, -, Hdb⟩
  obtain ⟨hrd, hne, hcl, hlen, hH⟩ := hp
  imod Fs.osSharedInv_rootsOk (L := etcd_dist.atCtx L') h.R (E := E) hE' $$ Hsh with %hRok
  have hjne : jd ≠ h.jr := fun he0 => hne (roots_snd_inj hRok.2.1 hrd (he0 ▸ hr))
  have hD2 : ∀ i ∈ D' ++ D, ∀ j b, WalFs.TDesc V'.now jd j → (b ≠ go!"db" ∨ e = false) →
      V'.now.entry j b ≠ some (.file i) := by
    intro i hi j b hdj hb he
    rcases hfs.2.2 i hi with ha | ha
    · exact not_inAreaDir_desc hfs.1 hr hrd hjne hdj he ha
    · exact ha j b hb he
  imod dataLeft0_crashG (G := G) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') (D' ++ D) V' h.R h.r dd h.jr jd hd ms
    n e blank _ E hE' hfs.2.1 hfs.1 hr hrd hjne hH hD2 (hstep jd ms n Dd hrd hRok) $$ Hsi Hr Hd Hsub Hlb [Hdb HP] Hall
    with ⟨%D1, Hn, Hl, Hr⟩
  · iframe Hdb HP
  imod Fs.osPathS_root (L := etcd_dist.atCtx L') h.R dd jd (DFrac.own 1) hrd hE' $$ Hsh with Hp
  icases permRest_take (etcd_dist.atCtx L') h.R h.r dd jd hRok hrd hne $$ Hperms with ⟨Hc, Hperms⟩
  imodintro
  iexists D1
  iframe Hr Hperms
  unfold dataAreaLeftA0
  iexists jd, Fs.namesOf V' jd (.except [])
  isplitr [Hp Hc Hn Hl]
  · ipureintro; exact ⟨hrd, hne, hcl, hlen, namesOf_nil_settled V' hfs.2.1 jd _⟩
  iframe Hos Hsh Hab Hp Hc Hn Hl

variable [go.BasicIntoValInj] in
/-- (B4 S22, 2026-12-04) **The data directory at a first start's crash, in `wal.bootResLeftD0`'s form**: from the
slot's data row before the backend's move (`dataKeepF h dd blank false`), the old generation's shared mode and what
`memberWal_crashLeft` gives back at the new generation `W'` (the shared modes and `osInv` at `L'`, the call
permissions of every root but the WAL area's, the claims on the directories given back, the crash rest with the WAL
area's files `D'` taken, the files `D` before taken under the area too): the data directory's area in the settled
form (`dataAreaLeftA0`, at the same `blank` as the WAL's row), the other roots' permissions, and the crash rest with
the data directory's files taken. (hF0e S3: `memberData_crashLeftG` at `e = false`.) -/
theorem memberData_crashLeft (L L' : GooseLocalGS GF) (h : WalH GF) (W' : WalFs.WalGS GF) (dd : GoString)
    (blank : Bool) (γc γo γk γdr : GName) (Q : Fs.OsState → Fs.OsState → Prop)
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist) (D' D : List Fs.Ino)
    (hr : (h.r, h.jr) ∈ h.R)
    (hfs : Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D' ++ D, WalFs.InAreaDir V'.now h.jr i) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ dataKeepF (hG := ⟨G, etcd_dist.atCtx L⟩) h dd blank false γc γo γk γdr -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.osSharedInv (L := etcd_dist.atCtx L) h.R -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗ Fs.osSharedInv (L := etcd_dist.atCtx L') h.R -∗
      Fs.osAboveInv (L := etcd_dist.atCtx L') -∗
      ([∗map] r' ↦ _u ∈ GMap.delete h.r (GMap.delete [] (Fs.permMap h.R)),
        Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) -∗
      ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
        Fs.osNames (L := etcd_dist.atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        (D' ++ D) true V' ={⊤}=∗
      ∃ D1 : List Fs.Ino,
        dataAreaLeftA0 (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } dd blank ∗
        ([∗map] r' ↦ _u ∈ GMap.delete dd (GMap.delete h.r (GMap.delete [] (Fs.permMap h.R))),
          Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          (D1 ++ (D' ++ D)) true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk #Hcr #Hsi #Hos #Hsh #Hab Hperms Hall Hr
  iapply memberData_crashLeftG L L' h W' dd blank false γc γo γk γdr
    iprop(crashed (hC := (etcd_dist.atCtx L).goose_crashGS)) Q V' D' D ⊤ (by simp) hr
    ⟨hfs.1, hfs.2.1, fun i hi => .inl (hfs.2.2 i hi)⟩
    (fun jd ms n Dd _ _ => dbStep_false (G := G) Q hA1 _ _ V' jd ms n blank Dd γc γo γk (D' ++ D))
    $$ Hk Hcr Hsi Hos Hsh Hab Hperms Hall Hr

variable [go.BasicIntoValInj] in
/-- (hF0e S3, 2026-12-06) **Both areas at a first start's crash, at either backend flag** (`memberAreas_crashLeft`
generalized): the crash rest with the files `D` taken before (none the WAL area's; no probe, and before the backend's
move nothing at all, of the data directory's), the data row at the backend flag `e`, and the `db` row `P` with its step
`hstep` (`memberData_crashLeftG`'s). -/
theorem memberAreas_crashLeftG (L L' : GooseLocalGS GF) (h : WalH GF) (blank e : Bool) (γc γo γk γdr : GName) (P : IProp GF)
    (dd : GoString)
    (hp : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i)
    (hDd : ∀ i ∈ D, ∀ j b, (b ≠ go!"db" ∨ e = false) → V'.now.entry j b ≠ some (.file i))
    (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E) (hEl : ↑walLentN ⊆ E)
    (hstep : letI := h.ext; letI := h.semOk; letI := h.has;
      ∀ (jd : Fs.Ino) (ms : DataSub) (n : Nat) (Dd : bbolt.Data) (Dx : List Fs.Ino), (dd, jd) ∈ h.R → Fs.RootsOk h.R →
        DbStep (G := G) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') V' E jd ms n e blank
          iprop(dataDbRow (hG := ⟨G, etcd_dist.atCtx L⟩) e ms n blank Dd γc γo γk ∗ P) Dx) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h -∗ walNoSaveF (hG := ⟨G, etcd_dist.atCtx L⟩) h blank -∗
      dataKeepF (hG := ⟨G, etcd_dist.atCtx L⟩) h dd blank e γc γo γk γdr -∗ P -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        D false V' ={E}=∗
      ∃ (D1 : List Fs.Ino),
        memberAreasLeft0 (hG := ⟨G, etcd_dist.atCtx L'⟩) dd ∗
        Fs.osNames (L := etcd_dist.atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        Fs.osSharedInv (L := etcd_dist.atCtx L') h.R ∗ Fs.osAboveInv (L := etcd_dist.atCtx L') ∗
        ([∗map] r' ↦ _u ∈ GMap.delete dd (GMap.delete h.r (GMap.delete [] (Fs.permMap h.R))),
          Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) ∗
        ⌜Fs.TreeWf h.R V'.now ∧ V'.2 = []⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          D1 true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk Hrow Hdk HP Hcr #Hos Hrest
  iunfold srvWalKeep at Hk
  icases Hk with ⟨Hi, Hc, #Hsi⟩
  ihave Hk : srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h $$ [Hi Hc]
  · iunfold srvWalKeep; iframe Hi Hc Hsi
  imod memberWal_crashLeft L L' h blank (srvWalDirOf dd) hp Q hQ V' D hD hr hrb henc E hE hE' hEl $$
    Hk Hrow Hcr Hos Hrest
    with ⟨%W', %D', Hw, Hjr, Hall, #Hsh, #Hab, Hperms, %hfs, Hrest⟩
  obtain ⟨-, hwf, hV2, hD'⟩ := hfs
  imod memberData_crashLeftG L L' h W' dd blank e γc γo γk γdr P Q V' D' D E hE' hr
    ⟨hwf, hV2, fun i hi => (List.mem_append.1 hi).elim (fun h => .inl (hD' i h)) (fun h => .inr (hDd i h))⟩
    (fun jd ms n Dd a b => hstep jd ms n Dd _ a b) $$ Hdk HP Hsi Hos Hsh Hab Hperms Hall Hrest
    with ⟨%D1, Hd, Hperms, Hrest⟩
  imodintro
  iexists D1 ++ (D' ++ D)
  iframe Hjr Hsh Hab Hperms Hrest
  isplitl [Hw Hd]
  · unfold memberAreasLeft0
    iexists { h.toWalA with W := W' }
    isplitr; · ipureintro; exact hr
    icases Hw with (⟨%hb, Hw, #Hpo⟩ | ⟨%hb, Hw⟩ | ⟨%hb, Hw⟩) <;> subst hb
    · ileft; iframe Hw Hpo Hd
    · iright; ileft; iframe Hw Hd
    · iright; iright; iframe Hw Hd
  · ipureintro; exact ⟨hwf, hV2⟩

variable [go.BasicIntoValInj] in
/-- (hF0e S3b, 2026-12-07) **`memberAreas_crashLeftG` over a WAL row `Rw`** (`memberWal_crashLeftR`'s). -/
theorem memberAreas_crashLeftGR (L L' : GooseLocalGS GF) (h : WalH GF) (blank e : Bool) (γc γo γk γdr : GName)
    (P Rw Po : IProp GF)
    (dd : GoString)
    (hp : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i)
    (hDd : ∀ i ∈ D, ∀ j b, (b ≠ go!"db" ∨ e = false) → V'.now.entry j b ≠ some (.file i))
    (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E)
    (hstep : letI := h.ext; letI := h.semOk; letI := h.has;
      ∀ (jd : Fs.Ino) (ms : DataSub) (n : Nat) (Dd : bbolt.Data) (Dx : List Fs.Ino), (dd, jd) ∈ h.R → Fs.RootsOk h.R →
        DbStep (G := G) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') V' E jd ms n e blank
          iprop(dataDbRow (hG := ⟨G, etcd_dist.atCtx L⟩) e ms n blank Dd γc γo γk ∗ P) Dx)
    (hRw : ∀ W' : WalFs.WalGS GF, letI := h.ext; letI := h.semOk; letI := h.has;
      ⊢ WalFs.walCrashWal h.W W' -∗ Rw ={E}=∗
        WalFs.dirDurable (W := W') h.r ∗ walRowLeft h W' blank ∗ Po) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h -∗ Rw -∗
      dataKeepF (hG := ⟨G, etcd_dist.atCtx L⟩) h dd blank e γc γo γk γdr -∗ P -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        D false V' ={E}=∗
      ∃ (D1 : List Fs.Ino),
        memberAreasLeft0 (hG := ⟨G, etcd_dist.atCtx L'⟩) dd ∗
        Fs.osNames (L := etcd_dist.atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        Fs.osSharedInv (L := etcd_dist.atCtx L') h.R ∗ Fs.osAboveInv (L := etcd_dist.atCtx L') ∗
        ([∗map] r' ↦ _u ∈ GMap.delete dd (GMap.delete h.r (GMap.delete [] (Fs.permMap h.R))),
          Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) ∗
        ⌜Fs.TreeWf h.R V'.now ∧ V'.2 = []⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          D1 true V' ∗ Po := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk Hrow Hdk HP Hcr #Hos Hrest
  iunfold srvWalKeep at Hk
  icases Hk with ⟨Hi, Hc, #Hsi⟩
  ihave Hk : srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h $$ [Hi Hc]
  · iunfold srvWalKeep; iframe Hi Hc Hsi
  imod memberWal_crashLeftR L L' h blank (srvWalDirOf dd) Rw Po hp Q hQ V' D hD hr hrb henc E hE hE' hRw $$
    Hk Hrow Hcr Hos Hrest
    with ⟨%W', %D', Hw, Hjr, Hall, #Hsh, #Hab, Hperms, %hfs, Hrest, HPo⟩
  obtain ⟨-, hwf, hV2, hD'⟩ := hfs
  imod memberData_crashLeftG L L' h W' dd blank e γc γo γk γdr P Q V' D' D E hE' hr
    ⟨hwf, hV2, fun i hi => (List.mem_append.1 hi).elim (fun h => .inl (hD' i h)) (fun h => .inr (hDd i h))⟩
    (fun jd ms n Dd a b => hstep jd ms n Dd _ a b) $$ Hdk HP Hsi Hos Hsh Hab Hperms Hall Hrest
    with ⟨%D1, Hd, Hperms, Hrest⟩
  imodintro
  iexists D1 ++ (D' ++ D)
  iframe Hjr Hsh Hab Hperms Hrest HPo
  isplitl [Hw Hd]
  · unfold memberAreasLeft0
    iexists { h.toWalA with W := W' }
    isplitr; · ipureintro; exact hr
    icases Hw with (⟨%hb, Hw, #Hpo⟩ | ⟨%hb, Hw⟩ | ⟨%hb, Hw⟩) <;> subst hb
    · ileft; iframe Hw Hpo Hd
    · iright; ileft; iframe Hw Hd
    · iright; iright; iframe Hw Hd
  · ipureintro; exact ⟨hwf, hV2⟩

variable [go.BasicIntoValInj] in
/-- (B4 S23, 2026-12-04) **Both areas at a first start's crash, in `memberAreasLeft0`'s form**: `memberWal_crashLeft`
then `memberData_crashLeft`, joined case by case (each WAL arm fixes `blank`, which the data row shares). From the
slot's `srvWalKeep` (whose shared mode the data half reads too), WAL row `walNoSaveF h blank` and data row before the
backend's move `dataKeepF h dd blank false` at the old generation `L`, its `crashed`, the new generation's `osInv` and the crash rest (nothing
taken yet): at the new generation, the settled areas of the data directory `dd`; and back, the WAL root's claim on its
other names, the call permissions of every root but the two areas', and the crash rest with both areas' files taken,
switched. (hF0e S3: `memberAreas_crashLeftG` at `e = false`, nothing taken before.) (hNS H7, N4 T4 rev. 2, 2026-12-08:
at the data row's `γc`, `γo`, over bbolt's crash premise `hA1`, at `⊤`: the opened `db` row's crash is an update,
`dbOpenF_crash`.) -/
theorem memberAreas_crashLeft (L L' : GooseLocalGS GF) (h : WalH GF) (blank : Bool) (γc γo γk γdr : GName)
    (dd : GoString)
    (hp : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist) (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h -∗ walNoSaveF (hG := ⟨G, etcd_dist.atCtx L⟩) h blank -∗
      dataKeepF (hG := ⟨G, etcd_dist.atCtx L⟩) h dd blank false γc γo γk γdr -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.osInv (L := etcd_dist.atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        [] false V' ={⊤}=∗
      ∃ (D1 : List Fs.Ino),
        memberAreasLeft0 (hG := ⟨G, etcd_dist.atCtx L'⟩) dd ∗
        Fs.osNames (L := etcd_dist.atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        Fs.osSharedInv (L := etcd_dist.atCtx L') h.R ∗ Fs.osAboveInv (L := etcd_dist.atCtx L') ∗
        ([∗map] r' ↦ _u ∈ GMap.delete dd (GMap.delete h.r (GMap.delete [] (Fs.permMap h.R))),
          Fs.osCallPerm (L := etcd_dist.atCtx L') r' 1) ∗
        ⌜Fs.TreeWf h.R V'.now ∧ V'.2 = []⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          D1 true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk Hrow Hdk #Hcr #Hos Hrest
  iapply memberAreas_crashLeftG L L' h blank false γc γo γk γdr iprop(crashed (hC := (etcd_dist.atCtx L).goose_crashGS)) dd
    hp Q hQ V' [] (by simp) (by simp) hr hrb henc ⊤ (by simp) (by simp) (by simp)
    (fun jd ms n Dd Dx _ _ => dbStep_false (G := G) Q hA1 _ _ V' jd ms n blank Dd γc γo γk Dx) $$ Hk Hrow Hdk Hcr Hcr Hos Hrest

end walBoot

end memberCrash
end EtcdGrove
end Perennial

end
