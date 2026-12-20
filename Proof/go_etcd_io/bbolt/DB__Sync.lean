/-
The proof of `Spec/go_etcd_io/bbolt/DB__Sync.lean` (R4-A, #88): `DB.Sync` takes no lock; the caller's
closer token and whole writer right exclude `Close` and every writer, so the writer slot lends it the
idle writer side (`wr_sync_begin`: the slot's syncing state `wrSync`). Outside crash mode, when the file
system does not fail (whole pages), the sync is `fdatasync.spec` at the coverage `whole`, with every
byte of the file taken around the sync step from the writer side and the store (`store_borrow`,
`sync_file_bytes`): on success the `OsMeta` synced with no cut (`mSyn`), what `boltWr γ 1 true` promises
`DB.Close` at `caller true`; otherwise (crash mode, or a file system that can fail) `fdatasync.spec` on
held ranges (`fdatasync.wp_R_storage`), which needs no bytes, and the synced flag promises nothing there (the slot's idle fact is under
`p.cs = none ∧ FsNoErr`). The side goes back with `wr_sync_end`: on success the right's count reset.
The logging (a debug line, and a deferred line of the outcome) is `DB.Begin_err`'s.
-/
module

public import Spec.go_etcd_io.bbolt.DB__Sync
public import Spec.go_etcd_io.bbolt.fdatasync
public import Proof.go_etcd_io.bbolt.Inv.SyncUses
public import Proof.go_etcd_io.bbolt.Inv.SyncBytes
public import Proof.go_etcd_io.bbolt.Inv.WrSlot
public import Proof.go_etcd_io.bbolt.Open.Facts
public import Proof.go_etcd_io.bbolt.Mmap.Infra
public import Proof.go_etcd_io.bbolt.Mmap.LoggerDefs
public import Proof.go_etcd_io.bbolt.Mmap.LoggerNe
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt
open _root_.Perennial.fmt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]

/-- A synced `OsMeta` with no cut is synced (`mSyn`). -/
private theorem mSyn_syncedNC (m : OsMeta) : mSyn { m.synced with cut := none } := by
  unfold mSyn OsMeta.synced
  refine ⟨rfl, Nat.le_refl _, rfl, rfl, [m.size], rfl, ?_⟩
  intro x hx; simp at hx; exact hx

/-- `wdbOK` reads the `OsMeta` only through its size and mappings. -/
private theorem wdbOK_m (w : WDb) (m' : OsMeta) (hs : m'.size = w.m.size) (hm : m'.maps = w.m.maps)
    (hok : wdbOK w) : wdbOK { w with m := m' } := by
  unfold wdbOK wdbSz at *
  simp only [hs, hm]
  exact hok

/-- **The idle writer side's parts that `DB.Sync` uses** (its `OsMeta` share, its halves of the
file's field, description and descriptor, the metas' and its `W` slots' bytes, its parts of the
committed state and freelist, the path), and back with any `OsMeta` of the same size. -/
private theorem wdbOwn_sync (B : BNs) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (w : WDb) :
    wdbOwn (GF := GF) B db p sp t0 w ⊢
      bMeta p w.C [] w.m ∗ db.[DB, go!"file"] ↦{DFrac.own (1 : Qp).half} w.f ∗
      fileOwn w.f w.fd p.path (DFrac.own (1 : Qp).half) ∗
      osFd w.fd (DFrac.own (1 : Qp).half) (dbFd p.ino) ∗
      metaOsBytes p (DFrac.own 1) w.C ∗ wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size ∗
      ghostVar B.cur (1 : Qp).half.half w.C ∗ ghostVar B.fl (1 : Qp).half w.fl ∗
      db.[DB, go!"path"] ↦{DFrac.own (1 : Qp).half} p.path ∗
      (∀ m' : OsMeta, ⌜m'.size = w.m.size⌝ -∗ bMeta p w.C [] m' -∗
        db.[DB, go!"file"] ↦{DFrac.own (1 : Qp).half} w.f -∗
        fileOwn w.f w.fd p.path (DFrac.own (1 : Qp).half) -∗
        osFd w.fd (DFrac.own (1 : Qp).half) (dbFd p.ino) -∗
        metaOsBytes p (DFrac.own 1) w.C -∗ wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size -∗
        ghostVar B.cur (1 : Qp).half.half w.C -∗ ghostVar B.fl (1 : Qp).half w.fl -∗
        db.[DB, go!"path"] ↦{DFrac.own (1 : Qp).half} p.path -∗
        wdbOwn B db p sp t0 { w with m := m' }) := by
  unfold wdbOwn wdbCore wdbCoreG dbPathLk
  iintro ⟨⟨Hcur, Hfl, Hmap, Hout, Hwv, Hfli, Hop, Hwa, Hrw, Hfile, ⟨Hpath, Hlk, Hsy⟩, Hdsz, Hmf,
    Hosm, Hfo, Hfd, Hmc, Hmob, Hwc, Hwb, Hjk⟩, Hst, Hflo, Hsp, Hrc⟩
  iframe Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl Hpath
  iintro %m' %hs Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl Hpath
  have e : ({ w with m := m' } : WDb).m.size = w.m.size := hs
  rw [e]
  iframe

/-- What `DB.Sync`'s sync step borrows the file's bytes with (`fdatasync.spec`'s `P`): the store's
invariant, the writer side's parts of the committed state and freelist, seven eighths of the closer
token (the database open), the metas' and the writer side's bytes. -/
private def syncP (B : BNs) (N : Namespace) (p : BFile) (w : WDb) : IProp GF :=
  iprop(inv (pagesN N) (pagesInv B p) ∗ ghostVar B.cur (1 : Qp).half.half w.C ∗
    ghostVar B.fl (1 : Qp).half w.fl ∗ ghostVar B.clo (1 : Qp).half () ∗
    ghostVar B.clo (1 : Qp).half.half () ∗ ghostVar B.clo (1 : Qp).half.half.half () ∗
    metaOsBytes p (DFrac.own 1) w.C ∗ wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size)

/-- What it gives back (`Q`, either outcome): `syncP` but the invariant. -/
private def syncQ (B : BNs) (p : BFile) (w : WDb) (_ : Bool) : IProp GF :=
  iprop(ghostVar B.cur (1 : Qp).half.half w.C ∗
    ghostVar B.fl (1 : Qp).half w.fl ∗ ghostVar B.clo (1 : Qp).half () ∗
    ghostVar B.clo (1 : Qp).half.half () ∗ ghostVar B.clo (1 : Qp).half.half.half () ∗
    metaOsBytes p (DFrac.own 1) w.C ∗ wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size)

/-- **The sync step's update** (`fdatasync.spec`'s, at the coverage `whole`): the store's slots
borrowed (`store_borrow`), the file's bytes as one range from 0 (`sync_file_bytes`), and back, durable
or not, with the same values. -/
private theorem sync_upd (B : BNs) (N : Namespace) (p : BFile) (w : WDb) (hok : wdbOK w)
    (hcs : p.cs = none) (hal : w.m.size % 4096 = 0) :
    ⊢ (syncP (GF := GF) B N p w ={⊤, ⊤ \ ↑(pagesN N)}=∗ ∃ R : List (Nat × List ByteG),
        ⌜bCovOk p .whole w.m R ∧ syncPrem (GF := GF) p plainA plainA w.m [] R⌝ ∗ bRanges p R ∗
        ∀ ok : Bool, bRanges p (if ok = true ∧ SyncCov.whole ≠ .noBytes then rDur R else R)
          ={⊤ \ ↑(pagesN N), ⊤}=∗ syncQ B p w ok) := by
  unfold syncP
  iintro ⟨#Hpi, Hcur, Hfl, H1, H2, H3, Hmob, Hwb⟩
  imod store_borrow B N p ⊤ CoPset.subseteq_top w.C w.fl $$ [Hpi Hcur Hfl H1 H2 H3]
    with ⟨%bs, Hcur, Hfl, H1, H2, H3, HS, HX, %hS, Hcl⟩
  · isplitr
    · iexact Hpi
    isplitl [Hcur]
    · iexact Hcur
    isplitl [Hfl]
    · iexact Hfl
    isplitl [H1]
    · iexact H1
    isplitl [H2]
    · iexact H2
    · iexact H3
  obtain ⟨hmo, htree, hbs, hfx⟩ := hS
  have h2 : 2 ≤ w.m.size / 4096 := by
    have h3 := hok.2.2.1
    have hroot := treeOK_root' w.C htree
    have : 3 * 4096 ≤ w.C.hwm * 4096 := Nat.mul_le_mul_right _ (by omega : 3 ≤ w.C.hwm)
    omega
  icases sync_file_bytes p w hok bs hmo hbs (fun f hf => (hfx f hf).2) h2 hal $$ [Hmob Hwb HS HX]
    with ⟨%xs, Hxs, %hxl, Hb⟩
  · isplitl [Hmob]
    · iexact Hmob
    isplitl [Hwb]
    · iexact Hwb
    isplitl [HS]
    · iexact HS
    · iexact HX
  imodintro
  iexists [(0, xs)]
  isplitr
  · ipureintro; exact ⟨fun _ _ => ⟨0, xs, rfl, rfl, hxl⟩, syncPrem_none hcs _ _ _ _ _⟩
  isplitl [Hxs]
  · iapply (bRanges_single p 0 xs).2 $$ Hxs
  iintro %ok Hys
  ihave Hys : bBytes p 0 (DFrac.own 1) (if ok = true then xs.map (fun x => durB x.1) else xs) $$ [Hys]
  · cases ok
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      iapply (bRanges_single p 0 xs).1 $$ Hys
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, ↓reduceIte, rDur, List.map_cons,
        List.map_nil]
      iapply (bRanges_single p 0 _).1 $$ Hys
  ispecialize Hb $$ %(if ok = true then xs.map (fun x => durB x.1) else xs)
  ihave Hb := Hb $$ %(by cases ok <;> simp) Hys
  icases Hb with ⟨Hmob, Hwb, HS, HX⟩
  imod Hcl $$ HS HX
  imodintro
  unfold syncQ
  isplitl [Hcur]
  · iexact Hcur
  isplitl [Hfl]
  · iexact Hfl
  isplitl [H1]
  · iexact H1
  isplitl [H2]
  · iexact H2
  isplitl [H3]
  · iexact H3
  isplitl [Hmob]
  · iexact Hmob
  · iexact Hwb

/-- **`DB.Sync`'s `fdatasync(db)`** (see the file header), with the idle writer side's parts
(`wdbOwn_sync`): the side back (but the path, which the deferred log reads), its facts, and the
outcome: success (`ok`; the side synced outside crash mode when the file system does not fail), or
an error, witnessing `¬ FsNoErr`, a `storageErr` one. -/
private theorem wp_sync_call (wp_fdatasync : fdatasync.spec (GF := GF) (hG := hG)) (B : BNs) (N : Namespace) (db : Loc)
    (p : BFile) (sp : Loc) (t0 : Nat) (w : WDb) (hok : wdbOK w) (hnsp : bNsOk p)
    (hosE : (↑osN : CoPset) ⊆ (⊤ : CoPset) \ ↑(pagesN N)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
        inv (pagesN N) (pagesInv B p) ∗
        bMeta p w.C [] w.m ∗ db.[DB, go!"file"] ↦{DFrac.own (1 : Qp).half} w.f ∗
        fileOwn w.f w.fd p.path (DFrac.own (1 : Qp).half) ∗
        osFd w.fd (DFrac.own (1 : Qp).half) (dbFd p.ino) ∗
        metaOsBytes p (DFrac.own 1) w.C ∗ wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size ∗
        ghostVar B.cur (1 : Qp).half.half w.C ∗ ghostVar B.fl (1 : Qp).half w.fl ∗
        ghostVar B.clo (1 : Qp).half () ∗ ghostVar B.clo (1 : Qp).half.half () ∗
        ghostVar B.clo (1 : Qp).half.half.half () ∗
        (∀ m' : OsMeta, ⌜m'.size = w.m.size⌝ -∗ bMeta p w.C [] m' -∗
          db.[DB, go!"file"] ↦{DFrac.own (1 : Qp).half} w.f -∗
          fileOwn w.f w.fd p.path (DFrac.own (1 : Qp).half) -∗
          osFd w.fd (DFrac.own (1 : Qp).half) (dbFd p.ino) -∗
          metaOsBytes p (DFrac.own 1) w.C -∗ wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size -∗
          ghostVar B.cur (1 : Qp).half.half w.C -∗ ghostVar B.fl (1 : Qp).half w.fl -∗
          db.[DB, go!"path"] ↦{DFrac.own (1 : Qp).half} p.path -∗
          wdbOwn B db p sp t0 { w with m := m' }) }}
      (App (Val #(functions fdatasync [])) (Val #db))
    {{ (err : GoInterface), RET #err; ghostVar B.clo (1 : Qp).half () ∗
        ghostVar B.clo (1 : Qp).half.half () ∗ ghostVar B.clo (1 : Qp).half.half.half () ∗
        ∃ (ok : Bool) (w' : WDb), (db.[DB, go!"path"] ↦{DFrac.own (1 : Qp).half} p.path -∗ wdbOwn B db p sp t0 w') ∗
          ⌜wdbOK w' ∧ (ok = true → p.cs = none → FsNoErr → wSynced w')⌝ ∗
          ((⌜ok = true ∧ err = interface.nil⌝) ∨
           (⌜ok = false ∧ err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ storageErr err)) }} := by
  iintro %Φ ⟨#Hpkg, #Hos, #Hci, #Hpi, Hosm, Hfile, Hfo, Hfd, Hmob, Hwb, Hcur, Hfl, H1, H2, H3, Hback⟩ HΦ
  by_cases hD : p.cs = none ∧ FsNoErr
  · obtain ⟨hcs, hfs⟩ := hD
    have hal : w.m.size % 4096 = 0 := hok.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 hfs
    ihave Hosm : bWShare p plainA w.m [] $$ [Hosm]
    · rw [bWShare_none hcs, ← bMeta_none hcs w.C [] w.m]; iexact Hosm
    ihave HP : syncP (GF := GF) B N p w $$ [Hcur Hfl H1 H2 H3 Hmob Hwb]
    · unfold syncP
      isplitr
      · iexact Hpi
      isplitl [Hcur]
      · iexact Hcur
      isplitl [Hfl]
      · iexact Hfl
      isplitl [H1]
      · iexact H1
      isplitl [H2]
      · iexact H2
      isplitl [H3]
      · iexact H3
      isplitl [Hmob]
      · iexact Hmob
      · iexact Hwb
    ihave Hupd := sync_upd B N p w hok hcs hal
    iapply wp_fdatasync db w.f w.fd p plainA plainA w.m [] .whole (DFrac.own (1 : Qp).half)
      (DFrac.own (1 : Qp).half) ((⊤ : CoPset) \ ↑(pagesN N)) (syncP B N p w) (syncQ B p w) hnsp hosE
      (fun h => absurd hcs h) $$ [Hfile Hfo Hfd Hosm HP Hupd]
    · iframe; iframe #
    inext
    iintro %err ⟨Hfile, Hfo, Hfd, Hr⟩
    icases Hr with (⟨%he, HQ, %c, Hosm⟩ | ⟨%he, #Hfe, HQ, Hosm⟩)
    · unfold syncQ
      icases HQ with ⟨Hcur, Hfl, H1, H2, H3, Hmob, Hwb⟩
      ihave Hosm : bMeta p w.C [] { w.m.synced with cut := none } $$ [Hosm]
      · rw [bMeta_none hcs]
        rw [bWShare_none hcs] at *
        simp only [OsMeta.syncedBy]
        iexact Hosm
      ihave Hw := Hback $$ %({ w.m.synced with cut := none } : OsMeta) %rfl Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl
      iapply HΦ
      isplitl [H1]
      · iexact H1
      isplitl [H2]
      · iexact H2
      isplitl [H3]
      · iexact H3
      iexists true, _
      iframe Hw
      isplitr
      · ipureintro
        exact ⟨wdbOK_m w _ rfl rfl hok, fun _ _ _ => mSyn_syncedNC w.m⟩
      ileft; ipureintro; exact ⟨rfl, he⟩
    · unfold syncQ
      icases HQ with ⟨Hcur, Hfl, H1, H2, H3, Hmob, Hwb⟩
      ihave Hosm : bMeta p w.C [] w.m $$ [Hosm]
      · rw [bMeta_none hcs, ← bWShare_none hcs plainA w.m []]; iexact Hosm
      ihave Hw := Hback $$ %w.m %rfl Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl
      iapply HΦ
      isplitl [H1]
      · iexact H1
      isplitl [H2]
      · iexact H2
      isplitl [H3]
      · iexact H3
      iexists false, _
      iframe Hw
      isplitr
      · ipureintro
        exact ⟨wdbOK_m w _ rfl rfl hok, fun h => absurd h (by decide)⟩
      iright; iframe Hfe; ipureintro; exact ⟨rfl, he⟩
  · iapply fdatasync.wp_R_storage wp_fdatasync db w.f w.fd p w.C [] w.m [] (fun _ => [])
        (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) hnsp
        (fun _ => ⟨List.nodup_nil, (fun s hs => by cases hs), (fun r hr => by cases hr)⟩)
      $$ [Hfile Hfo Hfd Hosm]
    · iframe; iframe #
      try (iapply BigSepL.bigSepL_nil.2; iempintro)
    inext
    iintro %err ⟨Hfile, Hfo, Hfd, -, Hr⟩
    icases Hr with (⟨%he, %m2, Hosm, %hm2⟩ | ⟨%he, #Hfe, Hosm⟩)
    · ihave Hw := Hback $$ %m2 %hm2.1 Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl
      iapply HΦ
      isplitl [H1]
      · iexact H1
      isplitl [H2]
      · iexact H2
      isplitl [H3]
      · iexact H3
      iexists true, _
      iframe Hw
      isplitr
      · ipureintro
        exact ⟨wdbOK_m w _ hm2.1 hm2.2.1 hok, fun _ h1 h2 => absurd ⟨h1, h2⟩ hD⟩
      ileft; ipureintro; exact ⟨rfl, he⟩
    · ihave Hw := Hback $$ %w.m %rfl Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl
      iapply HΦ
      isplitl [H1]
      · iexact H1
      isplitl [H2]
      · iexact H2
      isplitl [H3]
      · iexact H3
      iexists false, _
      iframe Hw
      isplitr
      · ipureintro
        exact ⟨wdbOK_m w _ rfl rfl hok, fun h => absurd h (by decide)⟩
      iright; iframe Hfe; ipureintro; exact ⟨rfl, he⟩

end proof

section main
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem DB.Sync_storage.wp_proof
    (wp_Logger : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], DB.Logger.spec (GF := GF) (hG := hG))
    (wp_fdatasync : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      fdatasync.spec (GF := GF) (hG := hG)) :
    DB.Sync_storage.spec (GF := GF) (hG := hG) := by
  intro _ _ _ db γ s
  wp_start as ⟨#Hdb, Hclo, Hwr⟩
  unfold isBolt isBoltDef isBoltP
  icases Hdb with ⟨%p, %sp, %t0, #Hcore, -, -, -, #Hslot⟩
  icases isBoltCoreP_bfile _ _ _ _ _ _ $$ Hcore with ⟨#Hci, %hnsp⟩
  ihave #Hcore2 := Hcore
  unfold isBoltCoreP
  icases Hcore2 with ⟨-, -, %Ht0, #Hpkg, #Hos, #Hfix, -, -, -, #Hpi, -⟩
  ihave #Hfix' := Hfix
  iunfold dbFixed at Hfix'
  icases Hfix' with ⟨-, -, ⟨%lg, #Hlg, #Hlgok⟩, -⟩
  ihave %Hlgty := dbFixed_logPtrTyped _ _ db sp lg $$ Hfix Hlg
  unfold boltCloser boltWr
  icases Hclo with ⟨Hclo, Hph⟩
  imod wr_sync_begin (bnsOf γ.gs γ.lvl) γ.ns db p sp t0 ⊤ CoPset.subseteq_top s $$ [Hslot Hclo Hwr]
    with ⟨%w, Hwo, Hc1, Hc2, Hc3, Hr, %Hwok⟩
  · iframe; iframe #
  have hosE : (↑osN : CoPset) ⊆ (⊤ : CoPset) \ ↑(pagesN γ.ns) := fun x hx =>
    CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
      Ht0.2.2 x ⟨nclose_subseteq γ.ns "pages" x hp, hx⟩⟩
  wp_auto
  icases wdbOwn_sync _ db p sp t0 w $$ Hwo with ⟨Hosm, Hfile, Hfo, Hfd, Hmob, Hwb, Hcur, Hfl, Hpath,
    Hback⟩
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_Logger db lg Ht0.2.1 $$ []
  · iframe #; unfold dbLogger; iexact Hlgok
  try wp_auto
  wp_bind (App (Val (GoInstruction (Convert go.untypedBool go.bool))) _)
  wp_apply wp_logger_ne_discard lg Hlgty $$ [] as %bl -
  · iframe #; unfold dbLogger; iexact Hlgok
  ihave %hgoos : ⌜goosLinux⌝ $$ []
  · iapply goosLinux_of_pkgInit $$ Hpkg
  ihave %hgoarch : ⌜goarchAmd64⌝ $$ []
  · iapply goarchAmd64_of_pkgInit $$ Hpkg
  unfold goosLinux at hgoos
  unfold goarchAmd64 at hgoarch
  cases bl
  · -- the logger is `discardLogger`: no logging
    wp_auto
    wp_bind (App (Val #(functions fdatasync [])) (Val #db))
    iapply wp_sync_call wp_fdatasync (bnsOf γ.gs γ.lvl) γ.ns db p sp t0 w Hwok hnsp hosE
      $$ [Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl Hc1 Hc2 Hc3 Hback]
    · isplitr
      · iexact Hpkg
      isplitr
      · iexact Hos
      isplitr
      · iexact Hci
      isplitr
      · iexact Hpi
      isplitl [Hosm]
      · iexact Hosm
      isplitl [Hfile]
      · iexact Hfile
      isplitl [Hfo]
      · iexact Hfo
      isplitl [Hfd]
      · iexact Hfd
      isplitl [Hmob]
      · iexact Hmob
      isplitl [Hwb]
      · iexact Hwb
      isplitl [Hcur]
      · iexact Hcur
      isplitl [Hfl]
      · iexact Hfl
      isplitl [Hc1]
      · iexact Hc1
      isplitl [Hc2]
      · iexact Hc2
      isplitl [Hc3]
      · iexact Hc3
      iexact Hback
    inext
    iintro %err ⟨Hc1, Hc2, Hc3, %ok, %w', Hw, %hw', Hres⟩
    ihave Hwo := Hw $$ Hpath
    imod wr_sync_end (bnsOf γ.gs γ.lvl) γ.ns db p sp t0 ⊤ CoPset.subseteq_top ok w' hw'
      $$ [Hc1 Hc2 Hc3 Hr Hwo] with ⟨Hclo, Hwr⟩
    · isplitr
      · iexact Hslot
      isplitl [Hc1]
      · iexact Hc1
      isplitl [Hc2]
      · iexact Hc2
      isplitl [Hc3]
      · iexact Hc3
      isplitl [Hr]
      · iexact Hr
      · iexact Hwo
    try wp_auto
    iapply HΦ
    isplitl [Hclo Hph]
    · iframe Hclo Hph
    icases Hres with (⟨%hok, %he⟩ | ⟨%hok, #Hfe⟩)
    · subst hok he
      ileft
      isplitr
      · ipureintro; rfl
      · iexact Hwr
    · obtain ⟨rfl, he⟩ := hok
      iright
      isplitr
      · ipureintro; exact he
      isplitr
      · iexact Hfe
      · iexact Hwr
  · -- not `discardLogger`: a debug line now, a line of the outcome deferred
    cases lg with
    | nil => iexfalso; unfold dbLogger boltLogger; iexact Hlgok
    | ok li =>
    ihave #Hlgok' : boltLogger (GF := GF) (.ok li) $$ []
    · unfold dbLogger; iexact Hlgok
    iclear Hlgok
    irename Hlgok' => Hlgok
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply wp_boltLog li _ _ [W8 115] _ [interface.mkOk go.string #p.path] _ iprop(True) _
      (by decide) (by decide) rfl $$ Hlgok [Hsl] [] [] as Hsl -
    · iframe
    · log_args_ok
    try wp_auto
    wp_bind (App (Val #(functions fdatasync [])) (Val #db))
    iapply wp_sync_call wp_fdatasync (bnsOf γ.gs γ.lvl) γ.ns db p sp t0 w Hwok hnsp hosE
      $$ [Hosm Hfile Hfo Hfd Hmob Hwb Hcur Hfl Hc1 Hc2 Hc3 Hback]
    · isplitr
      · iexact Hpkg
      isplitr
      · iexact Hos
      isplitr
      · iexact Hci
      isplitr
      · iexact Hpi
      isplitl [Hosm]
      · iexact Hosm
      isplitl [Hfile]
      · iexact Hfile
      isplitl [Hfo]
      · iexact Hfo
      isplitl [Hfd]
      · iexact Hfd
      isplitl [Hmob]
      · iexact Hmob
      isplitl [Hwb]
      · iexact Hwb
      isplitl [Hcur]
      · iexact Hcur
      isplitl [Hfl]
      · iexact Hfl
      isplitl [Hc1]
      · iexact Hc1
      isplitl [Hc2]
      · iexact Hc2
      isplitl [Hc3]
      · iexact Hc3
      iexact Hback
    inext
    iintro %err ⟨Hc1, Hc2, Hc3, %ok, %w', Hw, %hw', Hres⟩
    iapply wp_fupd
    icases Hres with (⟨%hok, %he⟩ | ⟨%hok, #Hfe⟩)
    · subst hok he
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      try wp_auto
      wp_apply wp_boltLog li _ _ [W8 115] _ [interface.mkOk go.string #p.path] _ iprop(True) _
        (by decide) (by decide) rfl $$ Hlgok [Hsl2] [] [] as Hsl2 -
      · iframe
      · log_args_ok
      try wp_auto
      ihave Hwo := Hw $$ Hpath
      imod wr_sync_end (bnsOf γ.gs γ.lvl) γ.ns db p sp t0 ⊤ CoPset.subseteq_top true w' hw'
        $$ [Hc1 Hc2 Hc3 Hr Hwo] with ⟨Hclo, Hwr⟩
      · isplitr
        · iexact Hslot
        isplitl [Hc1]
        · iexact Hc1
        isplitl [Hc2]
        · iexact Hc2
        isplitl [Hc3]
        · iexact Hc3
        isplitl [Hr]
        · iexact Hr
        · iexact Hwo
      imodintro
      try wp_auto
      iapply HΦ
      isplitl [Hclo Hph]
      · iframe Hclo Hph
      ileft
      isplitr
      · ipureintro; rfl
      · iexact Hwr
    · obtain ⟨rfl, he⟩ := hok
      obtain ⟨ii, rfl⟩ : ∃ ii, err = GoInterface.ok ii := by
        cases err with
        | nil => exact absurd rfl he.1
        | ok ii => exact ⟨ii, rfl⟩
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      try wp_auto
      try rw [hgoos, hgoarch]
      simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
        show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, List.set_cons_succ, List.set_cons_zero]
      wp_apply wp_boltLog li _ _ [W8 115, W8 115, W8 115, W8 118] _
        [interface.mkOk go.string #(go!"linux"), interface.mkOk go.string #(go!"amd64"),
          interface.mkOk go.string #p.path, GoInterface.ok ii] _ iprop(True) _
        (by decide) (by decide) rfl $$ Hlgok [Hsl2] [] [] as Hsl2 -
      · iframe
      · ihave #Hfmt := storageErr_fmt _ $$ Hfe
        log_args_ok
      try wp_auto
      ihave Hwo := Hw $$ Hpath
      imod wr_sync_end (bnsOf γ.gs γ.lvl) γ.ns db p sp t0 ⊤ CoPset.subseteq_top false w' hw'
        $$ [Hc1 Hc2 Hc3 Hr Hwo] with ⟨Hclo, Hwr⟩
      · isplitr
        · iexact Hslot
        isplitl [Hc1]
        · iexact Hc1
        isplitl [Hc2]
        · iexact Hc2
        isplitl [Hc3]
        · iexact Hc3
        isplitl [Hr]
        · iexact Hr
        · iexact Hwo
      imodintro
      try wp_auto
      iapply HΦ
      isplitl [Hclo Hph]
      · iframe Hclo Hph
      iright
      isplitr
      · ipureintro; exact he
      isplitr
      · iexact Hfe
      · iexact Hwr

theorem DB.Sync.wp_proof
    (hSync : DB.Sync_storage.spec (GF := GF) (hG := hG)) :
    DB.Sync.spec (GF := GF) (hG := hG) := by
  intro _ _ _ db γ s
  wp_start_folded as Hpre
  wp_apply hSync db γ s $$ Hpre as %err ⟨Hclo, Hr⟩
  iapply HΦ
  iframe Hclo
  icases Hr with (H | ⟨%he, #Herr, Hwr⟩)
  · ileft; iexact H
  · iright; iframe Hwr
    isplitr
    · ipureintro; exact he
    iapply storageErr_fmt _ $$ Herr

end main

end bbolt
end EtcdGrove
end Perennial
