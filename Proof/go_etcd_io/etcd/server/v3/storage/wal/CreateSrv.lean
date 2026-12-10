/- Lean-first (no Rocq counterpart).

**`wal.Create.specSrvF` proved from layer 1** (#85 A6, 2026-12-10; `Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateSrv.lean`,
its header's item 4, "the glue"): `wal.Create.specSrvF_holds`, from `wal.Create.spec` at every file-extension instance
(used at `free = true`) and the two open laws of `CreateOpen.lean` (`wal.Create.rmTmpLaw`, `wal.Create.cdaLaw`), likewise
at every instance; they are true of Go but not provable over the trusted model yet, and stay hypotheses.

- **The error arms are refuted.** The area covers every path (`walAreaCovAll`, specSrvF's premise), so the file system
  does not fail at the area's instances (`walAreaCovAll_noErr`): the arm before the rename carries `¬ FsNoErr ∨
  ¬ rmTmpLaw ∨ ¬ cdaLaw`, refuted by that and the two law hypotheses, the arm after it `¬ FsNoErr`.
- **The premises** of `Create`: the area's facts (`walAreaFreshAKF`: `InArea`, `cleanAbsPath`), its directory's fit
  (`a.fits`: `dir`, `dir.tmp` and the two files `Create` makes in `dir.tmp` fit, `createSrv_paths`), the metadata
  `walMetaEnc id cid` short and not empty (`walMetaEnc_length_lt`, `walMetaEnc_ne_nil`), and `walSrvMr`'s
  marshaller (`walSrvMr_createOk`).
- **The updates.** `Create`'s rename update is specSrvF's (`walCreateX`, its own `U`: `walCreateX_U`). Its end update
  (`walCreateEnd`, at `Q2' i w := Q2 (walCreateSrvH a w γt γl i md γh)`) opens specSrvF's: the open WAL `h` is named
  there, so its ghost names are allocated before the call (the shared handle's token `γt` and lock state `γl`, the
  history's authority `γh` at `walDurFresh md`'s empty history), and the fresh WAL's fragment the client hands over
  becomes `walHistH h [] true` with that authority and `Create`'s `walNamed`.
- **The handle.** `Create`'s quiescent handle with the area's `a.satM` is `walHdl`'s covered arm, shared at the
  pre-allocated names (`walOpenWS_alloc_at`, `walOpenWS_alloc`'s proof with the names given), so that the `h` of the
  post is the `h` the end update served.

The open WAL is `{ toWalA := a, inj, w, γ := ⟨γt, γl, i⟩, md := walMetaEnc id cid, γh }`, so `h.toWalA = a`. A defs
module (no linked result used); it unseals `walHistH` (`WalRecsH`), as `WalReopenLawHolds` does.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.CreateSrv
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Create
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OpenNames
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Varint
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

section pure
variable [GooseExts]

private theorem w64_lt_128p10 (x : w64) : uint.nat x < 128 ^ 10 :=
  Nat.lt_of_lt_of_le x.isLt (by decide)

/-- The server's WAL metadata is shorter than `2 ^ 41` (`Create`'s premise): two tags and two 64-bit varints. -/
theorem walMetaEnc_length_lt (id cid : w64) : (walMetaEnc id cid).length < 2 ^ 41 := by
  unfold walMetaEnc WalEnc.optVarintField
  rw [Wire.varintEnc_lt128 (by decide : 1 * 8 < 128), Wire.varintEnc_lt128 (by decide : 2 * 8 < 128)]
  have h1 := varintEnc_length_le 10 (uint.nat id) (by omega) (w64_lt_128p10 id)
  have h2 := varintEnc_length_le 10 (uint.nat cid) (by omega) (w64_lt_128p10 cid)
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The server's WAL metadata is not empty (`Create`'s premise). -/
theorem walMetaEnc_ne_nil (id cid : w64) : walMetaEnc id cid ≠ [] := by
  unfold walMetaEnc WalEnc.optVarintField
  rw [Wire.varintEnc_lt128 (by decide : 1 * 8 < 128)]
  simp

/-- **The paths `Create` builds in the area's WAL directory fit** (`Create.spec`'s premises at `free = true`): the
WAL directory `r/wal` of an area whose directory fits (`WalA.fits`) is shorter than `2 ^ 59`, and `r/wal`,
`r/wal.tmp` and the two files `Create` makes in the latter (its first segment and `CreateDirAll`'s probe `.touch`)
fit. -/
theorem createSrv_paths {r dir : GoString} (hin : WalFs.InArea r dir go!"wal") (hf : Fs.DirFits dir) :
    dir.length < 2 ^ 59 ∧ Fs.PathFits (dir ++ go!".tmp") ∧ Fs.PathFits dir ∧
      Fs.PathFits (Fs.child (dir ++ go!".tmp") (WalFs.walFileName 0 0)) ∧
      Fs.PathFits (Fs.child (dir ++ go!".tmp") go!".touch") := by
  have e1 : dir = Fs.child r go!"wal" := by rw [hin.2]; simp [Fs.child]; rfl
  have e2 : dir ++ go!".tmp" = Fs.child r (go!"wal" ++ go!".tmp") := by rw [e1]; simp [Fs.child]
  have hw : Fs.WinOk r := fun q hq hl =>
    hf.2 q (hq.trans (by rw [e1]; exact (List.prefix_append _ _).isInfix)) hl
  have hb : (go!"wal" ++ go!".tmp").length = 7 := by rfl
  have hl := hf.1
  have hl' := hf.1
  rw [e1] at hl
  simp only [Fs.child, List.length_append, List.length_cons] at hl
  have hw3 : (go!"wal").length = 3 := by rfl
  have htmp : Fs.PathFits (dir ++ go!".tmp") := by
    rw [e2]
    exact Fs.pathFits_child hw (by omega) (by omega)
  have hlt : (dir ++ go!".tmp").length = dir.length + 4 := by simp only [List.length_append]; rfl
  have hfn : (WalFs.walFileName 0 0).length = 37 := WalFs.walFileName_length 0 0
  have hto : (go!".touch").length = 6 := by rfl
  refine ⟨by omega, htmp, ⟨by omega, hf.2⟩, ?_, ?_⟩
  · exact Fs.pathFits_child htmp.2 (by omega) (by omega)
  · exact Fs.pathFits_child htmp.2 (by omega) (by omega)

end pure

section handle
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalFs.WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- **Sharing a handle at names allocated beforehand** (`WalFs.walOpenWS_alloc` with the token `γt` and the lock state
`γl` given): what lets a client name the open WAL before the handle exists (`Create`'s end update). -/
theorem walOpenWS_alloc_at (Sio : Fs.IoSet) (P : WalFs.WalPbIn GF) (Mr : WalEnc.WalMarshal) (w : Loc) (dir : GoString)
    (E : CoPset) (i : Nat) (γt γl : GName) :
    ghostVar (GF := GF) γt 1 true ∗ ghostVar (GF := GF) γl 1 (none : Option Qp) ∗
        WalFs.walHdl (W := W) Sio P Mr w dir i ⊢
      |={E}=> WalFs.walOpenWS (W := W) Sio P Mr w dir ⟨γt, γl, i⟩ 1 := by
  iintro ⟨Ht, Hl, Hh⟩
  ihave ⟨Hh, #Hm, #Hp, #Hs, #Hwp⟩ : iprop(WalFs.walHdl (W := W) Sio P Mr w dir i ∗
      (sync.isMutex (structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"mu" w) (BI.pure True : IProp GF) ∗
      isPkgInit (PROP := IProp GF) pkg_id.sync ∗
      globalAddr go_etcd_io.etcd.server.v3.storage.wal.SegmentSizeBytes ↦□ (W64 64000000) ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal))
    $$ [Hh]
  · icases WalFs.walHdl_open Sio P Mr w dir i $$ Hh with ⟨%h, Hh, %hD, %hmd, Hr, %hsat, %hi⟩
    icases WalFs.walHandleIn_lockFacts P Mr w dir h WalFs.TailMetaW $$ Hh with ⟨Hh, #Hm, #Hp, #Hs⟩
    icases WalFs.walHandleIn_pkgInit P Mr w dir h WalFs.TailMetaW $$ Hh with ⟨Hh, #Hwp⟩
    iframe Hm Hp Hs Hwp
    iapply WalFs.walHdl_close Sio P Mr w dir h hD hmd hsat i hi
    iframe Hh Hr
  imod inv_alloc WalFs.walShN E (WalFs.walShInv (W := W) Sio P Mr w dir ⟨γt, γl, i⟩) $$ [Hh Hl] with #Hinv
  · inext
    unfold WalFs.walShInv
    ileft
    iframe Hh Hl
  imodintro
  unfold WalFs.walOpenWS WalFs.walShPers
  iframe Ht Hinv Hm Hp Hs Hwp

end handle

section lift
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL `Create` opens over the area `a`**, at its handle `w`, incarnation `i`, metadata `md` and the ghost
names allocated before the call (see the file header). -/
def walCreateSrvH (a : WalA GF) (w : Loc) (γt γl : GName) (i : Nat) (md : List w8) (γh : GName) : WalH GF :=
  { toWalA := a, inj := inferInstance, w := w, γ := ⟨γt, γl, i⟩, md := md, γh := γh }

/-- **`wal.Create.specSrvF` from layer 1** (see the file header): `wal.Create.spec` at every file-extension instance
and the two open laws of `CreateOpen.lean`, likewise. -/
theorem wal.Create.specSrvF_holds
    (hCreate : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Create.spec (GF := GF) walSrvP walSrvMr)
    (hRm : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      wal.Create.rmTmpLaw (GF := GF) (hG := hG))
    (hCda : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      wal.Create.cdaLaw (GF := GF) (hG := hG)) :
    wal.Create.specSrvF (GF := GF) (hG := hG) := by
  intro lg dir mp id cid a Q1 Q2 hcov
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have hF : Fs.FsNoErr := walAreaCovAll_noErr a hcov
  iintro %Φ ⟨#Hpkg, #Hzap, #Hmp, Hk, HX, HE⟩ HΦ
  iunfold walAreaFreshAKF at Hk
  icases Hk with ⟨%hp, #Hao, #Hdur, Hpath, Hfree, Hperm, Htok⟩
  obtain ⟨hdir, hin, hca, -⟩ := hp
  subst hdir
  obtain ⟨hlen, htmp, hdirf, hfile, htouch⟩ := createSrv_paths hin a.fits
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  ihave %hmpl := ownSlice_len $$ Hmp
  have hmp : mp ≠ slice.nil := by
    intro h; subst h
    have h1 := hmpl.1
    exact walMetaEnc_ne_nil id cid (List.length_eq_zero_iff.1 (by rw [h1]; rfl))
  -- the open WAL's ghost names, before the call
  imod ghostVar_alloc (GF := GF) true with ⟨%γt, Ht⟩
  imod ghostVar_alloc (GF := GF) (none : Option Qp) with ⟨%γl, Hl⟩
  imod mono_list_own_alloc (GF := GF) (walDurFresh (walMetaEnc id cid)).H with ⟨%γh, Ha, -⟩
  iapply wp_fupd
  wp_apply (hCreate true lg a.R a.jr a.r a.dir go!"wal" mp (walMetaEnc id cid) 1
      (walCreateX a.dir (walMetaEnc id cid) wal.ExistFalseOk Q1) Q1
      (fun i w => Q2 (walCreateSrvH a w γt γl i (walMetaEnc id cid) γh)) wal.ExistFalseOk
      hin hnm hlen hca hmp (walMetaEnc_length_lt id cid) (walMetaEnc_ne_nil id cid) walSrvMr_createOk
      ⟨hF.on, htmp, hdirf⟩ hfile htouch) $$ [Hpath Hfree Hperm Htok HX HE Ha]
    as %w %err ⟨Hpath, Hres, Hout⟩
  · iframe Hzap Hmp Hao Hdur Hpath Hfree Hperm Htok HX
    isplitr [HE Ha]
    · iintro !> HU
      iapply walCreateX_U
      iexact HU
    -- the end update: specSrvF's, at the open WAL named now
    iunfold walCreateEnd
    iintro %i %w HQ1 #Hnm Hlen Hsyn Hnc
    ihave Hau := HE $$ %i %(walCreateSrvH a w γt γl i (walMetaEnc id cid) γh) [] HQ1 Hnc
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iauintro
    unfold atomic_acc
    isimp only [texist_nil, tforall_nil, Std.Tele.app]
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_nil] at Hacc
    icases Hacc with ⟨Hd, Hcl⟩
    irevert Hd
    dsimp only [Std.Tele.app]
    iintro Hd
    imodintro
    isplitr
    · iempintro
    isplit
    · iintro -
      icases Hcl with ⟨Hab, -⟩
      imod Hab $$ Hd with Hau
      imodintro
      iframe Ha Hlen Hsyn
      iexact Hau
    · iintro -
      icases Hcl with ⟨-, Hco⟩
      isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hco
      iapply Hco
      unfold walHistH walCreateSrvH
      iexists walDurFresh (walMetaEnc id cid)
      iframe Hd Ha Hnm
      ipureintro
      refine ⟨rfl, rfl, fun _ => ?_, rfl, rfl, rfl⟩
      intro hs es hm
      simp [walDurFresh] at hm
  -- the error arms are refuted: the file system does not fail, and the two laws hold
  icases Hout with (⟨%he, %i, HQ2, Hwf, #Hnm, Hlen, Hsyn, Hpur, Hcp, Hcl⟩ | ⟨%he, -⟩ | ⟨%he, -⟩)
  rotate_left
  · exfalso
    rcases he.2 with h | h | h
    · exact h hF
    · exact h hRm
    · exact h hCda
  · exact absurd hF he.2
  -- success: the handle shared at the names the end update served
  imod walOpenWS_alloc_at a.Sio walSrvP walSrvMr w a.dir ⊤ i γt γl $$ [Ht Hl Hwf] with Hws
  · iframe Ht Hl
    unfold WalFs.walHdl
    iright
    iframe Hwf
    ipureintro; exact a.satM
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; exact he
  iexists walCreateSrvH a w γt γl i (walMetaEnc id cid) γh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitl [Hws Hlen]
  · unfold storage.walOpen walCreateSrvH
    try dsimp only
    iframe Hws Hao Hlen
  isplitr
  · unfold walMetaIs walCreateSrvH
    ipureintro; rfl
  isplitl [Hpur]
  · unfold walPurgeRight walCreateSrvH
    iexact Hpur
  isplitl [HQ2]
  · iexact HQ2
  iframe Hpath Hres Hcp

end lift

end EtcdGrove
end Perennial
