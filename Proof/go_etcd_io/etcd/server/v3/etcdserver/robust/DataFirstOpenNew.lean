/- Lean-first (no Rocq counterpart).

**The first start's crash-mode open at the empty data** (#92, d4-hSC helper bopen, 2026-12-10; the cases
`DataFirstOpen.lean` leaves: an existing `db` at `∅`, and no `db`, which the open creates), the data store's
rep-independent parts:

* `crOutHA` and its lemmas (`E/BootFirstKOpen.lean`'s `crOutH` at the claim `.only [db]`): the claim after the open's
  outcome (nothing created, or `db` created at `i`), the data directory's shape kept (`dataLeftHA_crOut`), the name
  pending at the open's inode (`crOutHA_pend`);
* `dbKeepFS_lendCI`: the settled row's file at `∅` lent as the crash-mode `Open` takes it (`fileHoldsMDurCI`: a
  settled database or `init`'s partly written file), with a wand putting it back;
* `dataOpenUpdC`, `dataOpen0KC`: `dataOpenUpdG`/`dataOpen0K` at any claim whose `db` is absent or a file (the open
  creates the file at an absent name, `crOut`'s `some` outcome).

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFirstOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## The claim after the open's outcome -/

section pure
variable [GooseExts]

/-- The claim on `js` after the open's outcome `oc` (`crOut`'s): nothing created, or `db` created at `i`. -/
def crOutHA (js : Ino) (hs : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => hs
  | some (x, s, i) => hs.log x (crEnt js go!"db" i s) (<[go!"db" := .file i]> hs.cur)

theorem crEnt_writesA (js i : Ino) (s : Nat) (b : GoString) (hw : (crEnt js go!"db" i s).op.Writes js b) :
    b = go!"db" := by
  rcases hw with hw | ⟨j0, b0, hw⟩
  · simp [crEnt, MetaOp.slots] at hw; exact hw
  · simp [crEnt] at hw

theorem crOutHA_valAfter_ne (js : Ino) (hs : NamesH) (oc : Option (Nat × Nat × Ino)) (K : Nat → Prop) (b : GoString)
    (hb : b ≠ go!"db") : (crOutHA js hs oc).valAfter js K b = hs.valAfter js K b := by
  rcases oc with _ | ⟨x, s, i⟩
  · rfl
  exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hb (crEnt_writesA js i s b h.2))

theorem crOutHA_valAfter_db (js : Ino) (hs : NamesH) (oc : Option (Nat × Nat × Ino)) (K : Nat → Prop) :
    (crOutHA js hs oc).valAfter js K go!"db" = hs.valAfter js K go!"db" ∨
      ∃ x s i, oc = some (x, s, i) ∧ (crOutHA js hs oc).valAfter js K go!"db" = some (.file i) := by
  rcases oc with _ | ⟨x, s, i⟩
  · left; rfl
  have hw : (crEnt js go!"db" i s).op.Writes js go!"db" := .inl (by simp [crEnt, MetaOp.slots])
  by_cases hK : K x
  · right; refine ⟨x, s, i, rfl, ?_⟩
    simp only [crOutHA]
    rw [NamesH.valAfter_log_last' _ _ _ _ _ _ _ hK hw]
    exact GMap.lookup_insert_eq _ _ _
  · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hK h.1)

theorem crOutHA_ents (js : Ino) (hs : NamesH) (oc : Option (Nat × Nat × Ino)) :
    ∀ xe ∈ hs.ents, xe ∈ (crOutHA js hs oc).ents := by
  intro xe hxe
  rcases oc with _ | ⟨x, s, i⟩
  · exact hxe
  · simp [crOutHA, NamesH.log, hxe]

/-- `crOut`'s claim is `crOutHA`'s. -/
theorem crOutHA_cur_db (js : Ino) (hs : NamesH) (x s : Nat) (i : Ino) :
    (crOutHA js hs (some (x, s, i))).cur !! go!"db" = some (.file i) := by
  simp only [crOutHA, NamesH.log]
  exact GMap.lookup_insert_eq _ _ _

theorem valAfter_congr_writesA (h : NamesH) (j : Ino) (K K' : Nat → Prop) (b : GoString)
    (hK : ∀ xe ∈ h.ents, xe.2.1.op.Writes j b → (K xe.1 ↔ K' xe.1)) : h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  have e : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) :=
    List.filter_congr (fun xe hxe => by
      by_cases hw : xe.2.1.op.Writes j b
      · simp only [hK xe hxe hw]
      · simp only [hw, and_false])
  rw [e]

/-- **The open keeps the data directory's shape** (`dataLeftH_crOut` at `dataLeftHA`): `db` names a file or what it
named. -/
theorem dataLeftHA_crOut (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) (n : Nat)
    (blank : Bool) (oc : Option (Nat × Nat × Ino)) (hH : dataLeftHA jd cd (some (jm, cm, some (js, hs))) n blank) :
    dataLeftHA jd cd (some (jm, cm, some (js, crOutHA js hs oc))) n blank := by
  intro K hK
  have hK' : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hm hy
    simp only [dataHs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · rw [hc] at hm
      exact hK (crOutHA js hs oc) (by simp [dataHs]) y e E (crOutHA_ents js hs oc _ hm) hy
  obtain ⟨h1, h2, h3⟩ := hH K hK'
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm', cm', ss, hms, hjm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl⟩ := hms
  refine .inr ⟨jm, cm, _, rfl, hjm, h4, h5, ?_⟩
  rcases h6 with h6 | ⟨js', hs', hss, hjs, h9⟩
  · exact .inl h6
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  refine .inr ⟨js, _, rfl, hjs, ?_⟩
  rcases crOutHA_valAfter_db js hs oc K with he | ⟨x, s, i, -, he⟩
  · rw [he]; exact h9
  · exact .inr ⟨i, he⟩

/-- `dataLeftHA` at a larger bound (a crash keeping more entries is one of those kept below the smaller). -/
theorem dataLeftHA_mono (jd : Ino) (cd : DirCl) (ms : DataSub) (n n' : Nat) (blank : Bool) (hn : n ≤ n')
    (hH : dataLeftHA jd cd ms n blank) : dataLeftHA jd cd ms n' blank :=
  fun K hK => hH K (fun c hc y e E hm hy => hK c hc y e E hm (Nat.lt_of_lt_of_le hy hn))

/-- **The name pending at the open's inode** (`crOutH_pend` at `.only [db]`): every crash keeping the claim's entries
below the bound finds `db` absent or the open's file, when every earlier write of `db` is below the bound and the
outcome names `i0` (`crIno`). -/
theorem crOutHA_pend (js : Ino) (hs : NamesH) (n : Nat) (oc : Option (Nat × Nat × Ino)) (i0 : Ino)
    (hcoh : HistCoh hs js (.only [go!"db"])) (hwb : dbWritesBelow js hs n) (hcr : crIno go!"db" hs oc i0)
    (hnone : ∀ x s i, oc = some (x, s, i) → hs.cur !! go!"db" = none) :
    ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ (crOutHA js hs oc).ents → y < n → K y) →
      pendNamed i0 ((crOutHA js hs oc).valAfter js K go!"db") := by
  intro K hK
  have hold : hs.valAfter js K go!"db" = hs.cur !! go!"db" := by
    rw [valAfter_congr_writesA hs js K (fun _ => True) _
      (fun xe hxe hw => ⟨fun _ => trivial, fun _ => hK xe.1 xe.2.1 xe.2.2 (crOutHA_ents js hs oc _ hxe)
        (hwb xe hxe hw)⟩)]
    exact hcoh.2 _ (fun _ _ => trivial) _ (by simp [NameSet.Mem])
  unfold pendNamed
  rcases crOutHA_valAfter_db js hs oc K with he | ⟨x, s, i, rfl, he⟩
  · rw [he, hold]
    rcases oc with _ | ⟨x, s, i⟩
    · right; exact hcr
    · left; exact hnone x s i rfl
  · rw [he]; right
    simp only [crIno] at hcr
    rw [hcr]

end pure

/-! ## The row's file at `∅`, lent -/

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **`init`'s partly written file back into the settled row** (`dbKeepFS_ofFileC`'s `init` arm, at `∅`). -/
theorem dbKeepFS_ofInitC (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (blank : Bool) (γk : GName) (s0 : CState) (i : Ino)
    (htie : ∀ x : CSt, dbTie js hs n (some (i, x))) :
    ⊢ ghostVar γk (1 : Qp).half s0 -∗ ghostVar γk (1 : Qp).half s0 -∗
      bbolt.fileInitC (hG := ⟨G, L⟩) i ==∗ dbKeepFS (L := L) js hs n blank ∅ := by
  iintro Hv1 Hv2 Hf
  icases (bbolt.fileInitC_iff (hG := ⟨G, L⟩) i).1 $$ Hf with ⟨%m, %bs, Hm, Hb, %hI⟩
  obtain ⟨-, hsz, hlo, hhi⟩ := bbolt.initImgC_size hI
  imod ghostVar_update_halves (some (i, durSt m bs) : CState) γk _ _ $$ Hv1 Hv2 with ⟨Hv1, Hv2⟩
  icases csStartRes_split (L := L) (some (i, durSt m bs))
    (fun i' x e => by cases e; exact ⟨rfl, Nat.le_refl _⟩) $$ [Hm Hb] with ⟨Hi, Ht⟩
  · dsimp only [csStartRes, durSt]; iframe Hm; iexact Hb
  imodintro
  unfold dbKeepFS
  iexists γk, some (i, durSt m bs)
  iframe Hv1 Hi
  isplitr
  · unfold dbStOk
    imodintro
    iintro %f %hc
    have := durSt_crashed hlo hhi hc
    have hvm : (durSt m bs).vmeta = m := by simp [CSt.vmeta, durSt]
    unfold dbGoodI; ileft; ipureintro; rw [this, hvm]; exact hI
  isplitr
  · ipureintro; exact htie _
  iframe Hv2 Ht
  isplitr
  · ipureintro
    show (durSt m bs).Wf
    simp only [CSt.Wf, durSt, List.length_map]
    exact ⟨hsz.symm, Nat.le_refl _, Nat.zero_le _, trivial⟩
  unfold dbIdleS
  iexists m, bs
  isplitr; · ipureintro; rfl
  ileft; ipureintro; exact ⟨hI, rfl⟩

/-- **The settled row's file at `∅`, lent** (`dbKeepFS_lendC` at the empty data, where the row may also hold `init`'s
partly written file): when the row's state names a file `i`, the crash-mode `Open`'s `fileHoldsMDurCI i ∅`, with a
wand putting it back. -/
theorem dbKeepFS_lendCI (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (blank : Bool) :
    dbKeepFS (L := L) js hs n blank ∅ ⊢ ∃ s : CState, ⌜dbTie js hs n s⌝ ∗
      ((⌜s = none⌝ ∗ dbKeepFS (L := L) js hs n blank ∅) ∨
       ∃ i, ⌜sIno s = some i⌝ ∗ bbolt.fileHoldsMDurCI (hG := ⟨G, L⟩) i ∅ ∗
         (bbolt.fileHoldsMDurCI (hG := ⟨G, L⟩) i ∅ ==∗ dbKeepFS (L := L) js hs n blank ∅)) := by
  iintro H
  iunfold dbKeepFS at H
  icases H with ⟨%γk, %s, Hv1, Hi, #Hok, %htie, Hv2, Ht, %hwf, Hid⟩
  iexists s
  isplitr; · ipureintro; exact htie
  rcases s with _ | ⟨i, x⟩
  · ileft
    isplitr; · ipureintro; rfl
    iunfold dbKeepFS
    iexists γk, none
    iframe Hv1 Hi Hok Hv2 Ht Hid
    ipureintro; exact ⟨htie, hwf⟩
  iright
  iexists i
  isplitr; · ipureintro; rfl
  have htie' : ∀ x' : CSt, dbTie js hs n (some (i, x')) := fun x' K hK j hj => htie K hK j hj
  unfold dbIdleS
  icases Hid with ⟨%m, %bs, %hx, Hid⟩
  subst hx
  dsimp only [invResS, thrResS, metaRes, durSt]
  icases Hi with ⟨Hm1, Hb1⟩
  icases Ht with ⟨Hm2, Hb2⟩
  ihave Hm := (osMeta_halves (L := L) i m).2 $$ [Hm1 Hm2]
  · iframe Hm1 Hm2
  ihave Hb := (idleBytes_whole (L := L) i ⟨m, bs.map durB, 0, 0, .idle⟩ rfl (Nat.le_refl _)).2 $$ [Hb1 Hb2]
  · iframe Hb1 Hb2
  icases Hid with (⟨%hI, -⟩ | ⟨%hm, #Hrc, %hD⟩)
  · isplitl [Hm Hb]
    · unfold bbolt.fileHoldsMDurCI
      iright
      isplitr; · ipureintro; rfl
      iapply (bbolt.fileInitC_iff (hG := ⟨G, L⟩) i).2
      iexists m, bs
      iframe Hm Hb
      ipureintro; exact hI
    iintro Hf
    unfold bbolt.fileHoldsMDurCI
    icases Hf with (Hf | ⟨-, Hf⟩)
    · iapply dbKeepFS_ofFileC L js hs n blank ∅ γk _ i htie' (.inl rfl) $$ Hv1 Hv2 Hf
    · iapply dbKeepFS_ofInitC L js hs n blank γk _ i htie' $$ Hv1 Hv2 Hf
  obtain ⟨hmaps, hsz, hlo, hhi, himg, hlen⟩ := hm
  obtain ⟨hpos, hcut, hxs, hDr⟩ := hD
  isplitl [Hm Hb]
  · unfold bbolt.fileHoldsMDurCI
    ileft
    unfold bbolt.fileHoldsMDurC
    iexists m, bs
    iframe Hm Hb Hrc
    ipureintro; exact ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩
  iintro Hf
  unfold bbolt.fileHoldsMDurCI
  icases Hf with (Hf | ⟨-, Hf⟩)
  · iapply dbKeepFS_ofFileC L js hs n blank ∅ γk _ i htie' (.inl rfl) $$ Hv1 Hv2 Hf
  · iapply dbKeepFS_ofInitC L js hs n blank γk _ i htie' $$ Hv1 Hv2 Hf

end lend

/-! ## The open's update at any claim -/

section modes
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **The first open's update over the store, at any claim** (`dataOpenUpdG` where `db` may be absent: the open creates
it, `crOut`'s `some` outcome): for every claim `h` on `db` of `J` whose `db` is absent or a file, and code's quarter of
it, an `osAUnc` over the rest of the claim, the file as a crash leaves it (`openFileC`: nothing at an absent name) and
the payload at `(D, D)`, whose commit hands back the record's handoff and the claim after the outcome. -/
def dataOpenUpdC (path : GoString) (J : Fs.Ino) (D : backend.Data) (KB : backend.Data → backend.Data → IProp GF)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Pn : Fs.NamesH → IProp GF) : IProp GF :=
  onFs iprop(∀ (h : Fs.NamesH) (P : BParams) (W Pk : BNames → IProp GF),
    ⌜h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i)⌝ -∗ Pn h -∗
    Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h -∗
    Fs.osAUnc iprop(Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.threeQuarters) h ∗ bbolt.openFileC h go!"db" D ∗
        KB D D)
      (fun x : Option (Nat × Nat × Fs.Ino) × Fs.Ino => iprop(⌜crIno go!"db" h x.1 x.2⌝ ∗
        bkRecAt x.2 D KB IC Out gic gout γo P W Pk ∗
        crOut J (.only [go!"db"]) go!"db" h (DFrac.own Qp.threeQuarters) x.1))
      Qu ((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN))

private theorem srvRowShare_quartersC : srvRowShare = Qp.quarter + Qp.quarter :=
  Subtype.ext (by simp only [srvRowShare, Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter]; grind)

/-- **`dataOpen0K` at any claim** (the rep-independent part of a crash-mode open whose `db` may be absent): code's half
of the claim split in quarters, the directory's side kept for the closing wand. The closing wand joins the update's
quarter (in `Qu`) with the caller's part after the outcome (`crOut`) into `nameAtFQJ` at the outcome's inode. -/
theorem dataOpen0KC (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (J : Fs.Ino) (D : backend.Data)
    (KB : backend.Data → backend.Data → IProp GF) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (A : Fs.Ino → IProp GF) (Qu Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino,
      Qu x ⊢ A x.2 ∗ onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))
    (hQo : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino,
      A x.2 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare x.2 J) ⊢ Qo x) (Pn : Fs.NamesH → IProp GF) :
    onFs iprop(∃ (R : Fs.Roots) (d b : GoString) (dq : DFrac) (qc : Qp) (h : Fs.NamesH),
        ⌜dataBkPath cfg = child d b ∧ NameOk b ∧
          (h.cur !! b = none ∨ ∃ i, h.cur !! b = some (.file i)) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) ∗
      kbStepI KB IC ∗ kbSyncI KB Out ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard Out ∗ dataOpenUpdC (dataBkPath cfg) J D KB IC Out gic gout γo Qu Pn ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D Qu Qo P W Pk (.crash KB IC Out gic gout γo rfl hKBt) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨Hf, -⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own srvRowShare) hh ⊣⊢
      osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh ∗
        osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [srvRowShare_quartersC]
    exact osNames_frac (L := hG.goose_localGS) J (.only [go!"db"]) Qp.quarter Qp.quarter hh
  iintro ⟨Hn0, Hstep, Hsync, Hsv, Hso, Hupd⟩ %P %W %Pk
  simp only [newFileM, dataOpenUpdC, onFs_some hfs]
  icases Hn0 with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #HPn⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  icases osPathS_dfracHalf R dr dq J $$ Hp with ⟨Hp, Hp2⟩
  icases (osCallPerm_halves (callKey R dr) qc).1 $$ Hc with ⟨Hc, Hc2⟩
  icases (hsplit h).1 $$ Hn with ⟨Hn, Hq⟩
  isplitr
  · ipureintro; exact hnf
  isplitr [Hstep Hsync Hsv Hso]
  rotate_left
  · iframe Hstep Hsync Hsv Hso
  iexists J, go!"db", NameSet.only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  simp only [osCrOwn, osCrSplit]
  isplitr
  · ipureintro
    refine ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun J' hJ => ?_⟩
    rcases hi with hi | ⟨i, hi⟩ <;> simp [hi] at hJ
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, dr, dfracHalf dq, qc.half
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  isplitl [Hq]
  · iexact Hq
  isplitl [Hupd Hn]
  · iapply Hupd $$ %h %P %W %Pk %hi HPn Hn
  iintro %x %oc %hcr HQ Hout
  ihave HQ := hQu x $$ HQ
  isimp only [onFs_some hfs] at HQ
  icases HQ with ⟨HW, %h', Hq'⟩
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [osCrOutO, crOut]
    icases osNames_agree J (.only [go!"db"]) _ _ h' h $$ Hq' Hout with %hh
    subst hh
    ihave Hn := (hsplit h').2 $$ [Hq' Hout]
    · iframe Hq' Hout
    iapply hQo (none, x.2)
    iframe HW
    isimp only [nameAtFQJ, onFs_some hfs]
    iexists R, dr, go!"db", dfracHalf dq, qc.half, h'
    iframe Hinv Hsh Hp2 Hc2 Hn
    ipureintro; exact ⟨hpath, hb, hcr, hfit⟩
  · simp only [osCrOutO, crOut]
    icases Hout with ⟨%hc, -, Hout⟩
    icases osNames_agree J (.only [go!"db"]) _ _ h' _ $$ Hq' Hout with %hh
    subst hh
    ihave Hn := (hsplit _).2 $$ [Hq' Hout]
    · iframe Hq' Hout
    simp only [crIno] at hcr
    subst hcr
    iapply hQo (some (y, s, x.2), x.2)
    iframe HW
    isimp only [nameAtFQJ, onFs_some hfs]
    iexists R, dr, go!"db", dfracHalf dq, qc.half, _
    iframe Hinv Hsh Hp2 Hc2 Hn
    ipureintro
    refine ⟨hpath, hb, ?_, hfit⟩
    exact GMap.lookup_insert_eq _ _ _

end modes

end Robust
end EtcdGrove
end Perennial

end
