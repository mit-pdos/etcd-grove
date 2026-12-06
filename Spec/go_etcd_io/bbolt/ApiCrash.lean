/-
**bbolt's crash record** (W3 of `plans/bbolt-crash-plan.md` §3; Lean-first, no Rocq counterpart): what
C-I1's `dbCrashKeep`/`dbCrashHole` (`Proof/go_etcd_io/etcd/server/v3/storage/backend/CrashLaws.lean`)
are, sealed, and the laws of them that need no file reasoning.

`boltCrashRec γ i0 Dl Dn`: half of the committed data at its version `ν` (`boltStateV γ ½ Dn ν`) and the
crash record's evidence `cRec`: the file's crash invariant (`csInvIR` at `crashN γ.ns`, its client
resource `bR`), the crash names' registration (`cnReg`, so the committed data's crash part is the
invariant's), and either `syncedE ν` (the commit that made `ν` finished its second sync) or the
history's element of `ν - 1` (`histE`), whose data is `Dl` or `Dn`. The hole keeps the evidence and
the history's element of `ν` (`Dn`), which the next commit's record takes as its fallback.

* `boltCrashRec_take`, `boltCrashRec_putSame`, `boltCrashRec_putStep`, `boltCrashRec_close`: the
  repackaging laws (C-I1's `take`, `putSame`, `putStep`, `close`).
* `fileHoldsMDur i D` (moved here from `backend/FileDur.lean` by W5, text unchanged; the backend's
  `fileHoldsMDur` is this one): bbolt's `fileHoldsM i D` with every byte durable (`durB`) and the
  size's crash bounds collapsed (`lo = hi = size`), written over bbolt's public API (`boltImage`,
  `boltImageRcpt`), so no new bbolt law is needed for it (`fileHoldsMDur_holds`, by
  `fileHoldsM_of_image`). What the crash-mode `DB.Close` (`DB.Close.specC`) hands over in the record's
  place; `backend.fileHoldsMDur_crash`: a file the new tree names comes back whole at the new
  generation.
-/
module

public import Spec.go_etcd_io.bbolt.Api
public import GooseLang.Ext.Fs.FsNoErr
public import Spec.go_etcd_io.bbolt.CrashPremise
import all Spec.go_etcd_io.bbolt.Api
import Proof.go_etcd_io.bbolt.CrashMode
import Proof.go_etcd_io.bbolt.Inv.BFileOps
import Proof.go_etcd_io.bbolt.Read.PubWBkt
import Proof.go_etcd_io.bbolt.Read.TxBytes
import Proof.go_etcd_io.bbolt.Crash.Ok
import Proof.os.CrashFileQ

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open Iris Iris.BI Iris.ProofMode

section crec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **The crash record's evidence** at version `ν` (see the file header). -/
private def cRecDef (B : BNs) (N : Namespace) (i0 : Ino) (c : CsN) (Dl Dn : Data) (ν : Nat) : IProp GF :=
  iprop(⌜c.gc = B.bq ∧ c.N = crashN N ∧ FsNoErr⌝ ∗ csInvIR c.N i0 c.g c.ga c.gc bCsOk (bR c.cg) ∗
    cnReg B (some c.cg) ∗
    (syncedE c.cg ν ∨ ∃ P : Data, histE c.cg (ν - 1) P ∗ ⌜1 ≤ ν ∧ (P = Dl ∨ P = Dn)⌝))

private instance cRecDef_persistent (B : BNs) (N : Namespace) (i0 : Ino) (c : CsN) (Dl Dn : Data)
    (ν : Nat) : Persistent (cRecDef (GF := GF) B N i0 c Dl Dn ν) := by
  unfold cRecDef; infer_instance

/-- **The crash record of the open database `γ`, whose file is the inode `i0`** (exclusive; C-I1's
`dbCrashKeep`): the committed data `Dn` (half of it, at its version), the data `Dl` its file falls
back to (see the file header). -/
@[no_expose] def boltCrashRec (γ : BoltName) (i0 : Ino) (Dl Dn : Data) : IProp GF :=
  iprop(∃ (ν : Nat) (c : CsN), boltStateV γ (1 : Qp).half Dn ν ∗
    cRecDef (bnsOf γ.gs) γ.ns i0 c Dl Dn ν)

/-- **The crash record with its half lent at version `ν`** (C-I1's `dbCrashHole`). -/
@[no_expose] def boltCrashHole (γ : BoltName) (i0 : Ino) (Dl Dn : Data) (ν : Nat) : IProp GF :=
  iprop(∃ c : CsN, cRecDef (bnsOf γ.gs) γ.ns i0 c Dl Dn ν ∗ histE c.cg ν Dn)

variable [sem : go.Semantics]

/-- **Version `ν` of `γ` finished its commit's second `fdatasync`** (persistent; `True` outside crash
mode, B8 of `notes/bbolt-durability-core.md`): the synced mark's lower bound at `γ`'s registered crash
names. What `Tx.Commit.spec`'s success post gives; `boltCrashRec_synced` drops the record's fallback
with it. -/
@[no_expose] def boltSynced (γ : BoltName) (ν : Nat) : IProp GF :=
  syncedB (bnsOf γ.gs) ν

@[instance] theorem boltSynced_persistent (γ : BoltName) (ν : Nat) :
    Persistent (boltSynced (GF := GF) γ ν) := by
  unfold boltSynced; infer_instance

/-- **A synced version's record falls back to its own data** (B8): the client's share of the
committed data pins the record's version (`boltStateV_agree`), and the synced mark of that version
is the evidence's left disjunct (the registered names agree, `cnReg_agree`), so `Dl` can be
dropped. -/
theorem boltCrashRec_synced (γ : BoltName) (i0 : Ino) (Dl Dn : Data) (q : Qp) (ν : Nat) :
    boltCrashRec (GF := GF) γ i0 Dl Dn ∗ boltStateV γ q Dn ν ∗ boltSynced γ ν ⊢
      boltCrashRec γ i0 Dn Dn ∗ boltStateV γ q Dn ν := by
  iintro ⟨Hrec, Hs, #Hsy⟩
  unfold boltCrashRec
  icases Hrec with ⟨%ν', %c, Hs', #Hrec⟩
  ihave %hv := boltStateV_agree (GF := GF) γ (1 : Qp).half q Dn Dn ν' ν $$ [Hs' Hs]
  · iframe
  obtain ⟨-, rfl⟩ := hv
  iframe Hs
  iexists _, c
  iframe Hs'
  unfold cRecDef
  icases Hrec with ⟨%hc, #Hinv, #Hreg, -⟩
  iframe Hinv Hreg
  isplitr
  · ipureintro; exact hc
  ileft
  unfold boltSynced syncedB
  icases Hsy with ⟨%o, #Hro, #Hso⟩
  ihave %ho := cnReg_agree _ (some c.cg) o $$ [Hreg Hro]
  · iframe #
  subst ho
  unfold syncedM
  iexact Hso

/-- **A hole at a synced version falls back to its own data** (B8′): the synced mark of the hole's version
`ν` (what `Tx.Commit.spec`'s update hands over in its commit, the mark of the version the commit starts from)
is the evidence's left disjunct, so `Dl` can be dropped. A client of a crash record applies it at its commit,
before `boltCrashRec_putStep`, whose fallback is then the data before the commit (`if S = Dn then Dn else Dn`),
whatever commits overtook the post's mark. -/
theorem boltCrashHole_synced (γ : BoltName) (i0 : Ino) (Dl Dn : Data) (ν : Nat) :
    boltCrashHole (GF := GF) γ i0 Dl Dn ν ∗ boltSynced γ ν ⊢ boltCrashHole γ i0 Dn Dn ν := by
  iintro ⟨Hh, #Hsy⟩
  unfold boltCrashHole
  icases Hh with ⟨%c, #Hrec, #He⟩
  iexists c
  iframe He
  unfold cRecDef
  icases Hrec with ⟨%hc, #Hinv, #Hreg, -⟩
  iframe Hinv Hreg
  isplitr
  · ipureintro; exact hc
  ileft
  unfold boltSynced syncedB
  icases Hsy with ⟨%o, #Hro, #Hso⟩
  ihave %ho := cnReg_agree _ (some c.cg) o $$ [Hreg Hro]
  · iframe #
  subst ho
  unfold syncedM
  iexact Hso

/-- **A client holding the committed data can supply a commit update** from `D` to `S` (the versioned update
`Tx.Commit` takes; its commit drops the pre-version's synced mark it is handed, B8′). -/
theorem boltState_commit_au (γ : BoltName) (D S : Data) :
    boltState (GF := GF) γ 1 D ⊢
      AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = D⌝ ∗ boltSynced γ ν ∗ boltStateV γ 1 S (ν + 1), COMM boltState γ 1 S }> := by
  unfold boltState boltStateV; exact boltState_commit_au' _ _ _ _ (boltSynced γ)

/-- **A commit update over `boltState` is one over `boltStateV`** (what a caller holding the
unversioned update gives `Tx.Commit`; its commit drops the pre-version's synced mark, B8′). -/
theorem commitAU_of_unversioned (γ : BoltName) (Db Dn : Data) (Q : IProp GF) :
    AU <{ ∃∃ (D' : Data), boltState (GF := GF) γ 1 D' }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = Db⌝ ∗ boltState γ 1 Dn, COMM Q }> ⊢
      AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = Db⌝ ∗ boltSynced γ ν ∗ boltStateV γ 1 Dn (ν + 1), COMM Q }> := by
  unfold boltState boltStateV; exact commitAU_versioned _ _ _ _ _ (boltSynced γ)

/-- The committed data's crash part, in crash mode, holds the history's element of its version. -/
private theorem crashPart_histE (B : BNs) (g : CsG) (q : Qp) (D : Data) (ν : Nat) :
    cnReg (GF := GF) B (some g) ∗ crashPart B q D ν ⊢ crashPart B q D ν ∗ histE g ν D := by
  unfold crashPart
  iintro ⟨#Hr, %o, #Hr', Hc⟩
  ihave %ho := cnReg_agree B (some g) o $$ [Hr Hr']
  · iframe #
  subst ho
  icases (cpart_some g q D ν).1 $$ Hc with ⟨Hv, #He⟩
  iframe He
  iexists (some g)
  iframe Hr
  iapply (cpart_some g q D ν).2
  iframe Hv; iframe #

/-- **C-I1's `take`**: the half at its version, and the hole. -/
theorem boltCrashRec_take (γ : BoltName) (i0 : Ino) (Dl Dn : Data) :
    boltCrashRec (GF := GF) γ i0 Dl Dn ⊢
      ∃ ν, boltStateV γ (1 : Qp).half Dn ν ∗ boltCrashHole γ i0 Dl Dn ν := by
  unfold boltCrashRec boltCrashHole boltStateV boltStateVDef
  iintro ⟨%ν, %c, ⟨Hs, Hbq, Hcp⟩, #Hrec⟩
  ihave #Hreg : cnReg (GF := GF) (bnsOf γ.gs) (some c.cg) $$ []
  · unfold cRecDef; icases Hrec with ⟨-, -, $, -⟩
  icases crashPart_histE (bnsOf γ.gs) c.cg _ Dn ν $$ [Hcp] with ⟨Hcp, #He⟩
  · iframe; iframe #
  iexists ν
  iframe Hs Hbq Hcp
  iexists c
  iframe #

/-- **C-I1's `putSame`**: the half back at the same version. -/
theorem boltCrashRec_putSame (γ : BoltName) (i0 : Ino) (Dl Dn : Data) (ν : Nat) :
    boltCrashHole (GF := GF) γ i0 Dl Dn ν ∗ boltStateV γ (1 : Qp).half Dn ν ⊢
      boltCrashRec γ i0 Dl Dn := by
  unfold boltCrashRec boltCrashHole
  iintro ⟨⟨%c, #Hrec, -⟩, Hs⟩
  iexists ν, c
  iframe Hs; iframe #

open Classical in
/-- **C-I1's `putStep`**: the half back one commit later; the fallback is the data of `ν`, `Dn`
(the hole's history element), or stays `Dl` when the commit kept the data. -/
theorem boltCrashRec_putStep (γ : BoltName) (i0 : Ino) (Dl Dn S : Data) (ν : Nat) :
    boltCrashHole (GF := GF) γ i0 Dl Dn ν ∗ boltStateV γ (1 : Qp).half S (ν + 1) ⊢
      boltCrashRec γ i0 (if S = Dn then Dl else Dn) S := by
  unfold boltCrashRec boltCrashHole
  iintro ⟨⟨%c, #Hrec, #He⟩, Hs⟩
  iexists (ν + 1), c
  iframe Hs
  unfold cRecDef
  icases Hrec with ⟨%hc, #Hinv, #Hreg, -⟩
  iframe Hinv Hreg
  isplitr
  · ipureintro; exact hc
  iright
  iexists Dn
  rw [show ν + 1 - 1 = ν by omega]
  iframe He
  ipureintro
  refine ⟨by omega, ?_⟩
  by_cases h : S = Dn
  · rw [if_pos h]; exact .inr h.symm
  · rw [if_neg h]; exact .inl rfl

/-- **C-I1's `close`**: the half back (a write transaction may be live: no commit is in flight). -/
theorem boltCrashRec_close (γ : BoltName) (i0 : Ino) (Dl Dn : Data) :
    boltCrashRec (GF := GF) γ i0 Dl Dn ⊢ boltState γ (1 : Qp).half Dn := by
  unfold boltCrashRec
  iintro ⟨%ν, %c, Hs, -⟩
  iapply (boltState_eq_V (GF := GF) γ (1 : Qp).half Dn).2
  iexists ν; iexact Hs

/-- **C-I1's `_new`**: a fresh write transaction (it holds `rwlock`: its registration carries the
synced mark of its view's version, `regX`), the database syncing (`boltSyncs`) in a run where the
file system does not fail, and the half of the committed data give the record at `(D, D)`, its
evidence the synced mark. Crash mode is on by `crashMode_on`. -/
theorem boltCrashRec_new (hfs : Fs.FsNoErr) (γ : BoltName) (i0 : Ino) (D : Data)
    (tx : Loc) :
    boltSyncs (GF := GF) γ ∗ boltIno γ i0 ∗ boltState γ (1 : Qp).half D ∗ boltTx tx γ 1 (TxView.wr D) ⊢
      boltCrashRec γ i0 D D ∗ boltTx tx γ 1 (TxView.wr D) := by
  unfold boltSyncs boltIno boltState boltStateDef boltTx
  iintro ⟨⟨%db', Hdl', #Hns, #Hngs⟩, ⟨%t0', Ht0'⟩, ⟨%ν, Hs⟩, Htx⟩
  ihave Ht := (boltTxDef_wtxWQ _ _ tx 1 (TxView.wr D) rfl).1 $$ Htx
  icases Ht with ⟨%K, %r, %c, %X, %HK, #Hfull, #Hvf, Hv, Hw, Hst, %Hf⟩
  obtain ⟨hKB, hKN, hTc⟩ := HK
  icases wtxWQ_reg_rw K tx r true 1 X $$ Hw with ⟨Hw, #Hreg, %hrw⟩
  ihave #Hcore : isBoltCoreP (GF := GF) K.B K.N K.db K.p K.sp K.t0 $$ []
  · unfold BC.full isBoltP; icases Hfull with ⟨$, -⟩
  rw [hKB, hKN]
  -- crash mode
  ihave %hcm := crashMode_on _ γ.ns K.db db' K.p K.sp K.t0
    $$ [Hdl' Hns Hngs Hcore]
  · iframe Hdl'; iframe #; ipureintro; exact hfs
  obtain ⟨cc, hcc, hcN, hcgc⟩ := hcm
  icases isBoltCoreP_bfile _ _ _ _ _ _ $$ Hcore with ⟨#Hci, -⟩
  ihave #Hinv := bCsInv_some K.p cc hcc $$ Hci
  ihave #Hmd := isBoltCoreP_mode _ _ _ _ _ _ $$ Hcore
  icases bMode_some _ _ _ K.p cc hcc $$ Hmd with ⟨-, #Hreg'⟩
  -- the file is `i0`
  ihave %h0 : ⌜(K.t0, K.p.ino) = (t0', i0)⌝ $$ [Ht0']
  · unfold isBoltCoreP t0At
    icases Hcore with ⟨-, #Ht0, -⟩
    icombine Ht0 Ht0' gives %h
    ipureintro; exact h.2
  have hino : K.p.ino = i0 := (Prod.mk.inj h0).2
  -- the version is the writer's
  unfold boltStateVDef
  icases Hs with ⟨Hs1, Hbq, Hcp⟩
  icombine Hst Hs1 gives %hv
  have hνX : X.v.txid = ν := (Prod.mk.inj hv.2).2
  -- the synced mark
  ihave #HX := reg_regX _ _ _ $$ Hreg
  icases regX_rw _ _ hrw $$ HX with ⟨%v, #Hvo, #Hsb⟩
  ihave %hvv := viewOf_agree r v X.v $$ [Hvo Hvf]
  · iframe #
  subst hvv
  unfold syncedB
  icases Hsb with ⟨%o, #Hro, #Hso⟩
  ihave %ho := cnReg_agree _ (some cc.cg) o $$ [Hreg' Hro]
  · iframe #
  subst ho
  unfold syncedM
  isplitl [Hs1 Hbq Hcp]
  · unfold boltCrashRec boltStateV boltStateVDef cRecDef
    iexists ν, cc
    iframe Hs1 Hbq Hcp
    rw [← hino]
    iframe Hinv Hreg'
    isplitr
    · ipureintro; exact ⟨hcgc, hcN, hfs⟩
    ileft
    rw [← hνX]; iexact Hso
  · iapply (boltTxDef_wtxWQ _ _ tx 1 (TxView.wr D) rfl).2
    iexists K, r, c, X
    iframe Hv Hw Hst Hfull Hvf
    ipureintro
    exact ⟨⟨hKB, hKN, hTc⟩, Hf⟩

end crec

/-! ### A database file every byte of which is durable (W5) -/

section dur
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The file of inode `i` holds `D`, mappable, every byte durable** (see the file header). -/
def fileHoldsMDur (i : Ino) (D : Data) : IProp GF :=
  iprop(∃ (m : OsMeta) (bs : List w8), osMeta i (DFrac.own 1) m ∗
    osBytes i 0 (DFrac.own 1) (bs.map durB) ∗
    ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧ bbolt.boltImage bs D ∧
      bs.length ≤ bbolt.boltMaxMapSize⌝ ∗ bbolt.boltImageRcpt bs)

/-- A durable file holds its data, mappable (`fileHoldsM_of_image`). -/
theorem fileHoldsMDur_holds (i : Ino) (D : Data) :
    fileHoldsMDur (GF := GF) i D ⊢ bbolt.fileHoldsM i D := by
  unfold fileHoldsMDur
  iintro ⟨%m, %bs, Hm, Hb, %h, Hr⟩
  obtain ⟨hmaps, hsize, -, -, himg, hlen⟩ := h
  have hfst : (bs.map durB).map Prod.fst = bs := by simp [List.map_map, Function.comp_def]
  iapply bbolt.fileHoldsM_of_image i m (bs.map durB) D hmaps (by simpa using hsize)
    (by rw [hfst]; exact himg) (by simpa using hlen)
  iframe Hm Hb
  rw [hfst]; iexact Hr

/-- **`fileHoldsMDur` with the file's crash bookkeeping settled** (W6; what the crash-mode `Open`,
`Open.specC`, takes): as `fileHoldsMDur`, not empty (an empty file is initialized by `Open`, which
writes it), and the `OsMeta` has no sync cut (`cut = none`: the byte resources' candidates are the
state's, as after a crash or a sync with the bytes) and knows the crash sizes, each the size (`xs`). What `bbolt`'s crash invariant needs of a file it takes in: a settled
file after a crash has it (`backend.fileHoldsMDurC_crash`), and so has the file `DB.Close.specC` gives back; a
settled file of known non-empty data (`fileHoldsMDurS_C`). ((iii′), 2026-12-05: the citation was of a
`fileHoldsMDur_crashC` that never existed.) -/
def fileHoldsMDurC (i : Ino) (D : Data) : IProp GF :=
  iprop(∃ (m : OsMeta) (bs : List w8), osMeta i (DFrac.own 1) m ∗
    osBytes i 0 (DFrac.own 1) (bs.map durB) ∗
    ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧ 0 < bs.length ∧
      m.cut = none ∧ (∃ l, m.xs = some l ∧ ∀ x ∈ l, x = bs.length) ∧ bbolt.boltImage bs D ∧
      bs.length ≤ bbolt.boltMaxMapSize⌝ ∗ bbolt.boltImageRcpt bs)

/-- The settled file is a durable one. -/
theorem fileHoldsMDurC_dur (i : Ino) (D : Data) :
    fileHoldsMDurC (GF := GF) i D ⊢ fileHoldsMDur i D := by
  unfold fileHoldsMDurC fileHoldsMDur
  iintro ⟨%m, %bs, Hm, Hb, %h, Hr⟩
  obtain ⟨h1, h2, h3, h4, -, -, -, h7, h8⟩ := h
  iexists m, bs
  iframe Hm Hb Hr
  ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩

/-- **`fileHoldsMDur` with the file's crash bookkeeping settled, possibly empty** ((iii′), B4-R R4, 2026-12-05;
etcd-grove-03 #50 7439081520, coordinator-E 7439045295): `fileHoldsMDurC` without `0 < length`. No sync cut
(`cut = none`) and the crash sizes known, each the size (`xs`). What the file extension gives a file created
(`cut = none`) and synced with its bytes (`xs := some [size]`), as `SaveDBFrom`'s file (the snapshot directory's
saved files, `snapFileAt`), and what a crash leaves of a durable file (`backend.fileHoldsMDurS_crash`). An empty
file of `∅` is one (`boltImage [] ∅`), so the crash-mode `Open`'s `fileHoldsMDurC` follows only with the data
non-empty (`fileHoldsMDurS_C`). -/
def fileHoldsMDurS (i : Ino) (D : Data) : IProp GF :=
  iprop(∃ (m : OsMeta) (bs : List w8), osMeta i (DFrac.own 1) m ∗
    osBytes i 0 (DFrac.own 1) (bs.map durB) ∗
    ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧
      m.cut = none ∧ (∃ l, m.xs = some l ∧ ∀ x ∈ l, x = bs.length) ∧ bbolt.boltImage bs D ∧
      bs.length ≤ bbolt.boltMaxMapSize⌝ ∗ bbolt.boltImageRcpt bs)

instance fileHoldsMDurS_timeless (i : Ino) (D : Data) : Timeless (fileHoldsMDurS (GF := GF) i D) := by
  unfold fileHoldsMDurS boltImageRcpt fileRcpt; infer_instance

/-- The settled file is a settled possibly-empty one. -/
theorem fileHoldsMDurC_S (i : Ino) (D : Data) :
    fileHoldsMDurC (GF := GF) i D ⊢ fileHoldsMDurS i D := by
  unfold fileHoldsMDurC fileHoldsMDurS
  iintro ⟨%m, %bs, Hm, Hb, %h, Hr⟩
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := h
  iexists m, bs
  iframe Hm Hb Hr
  ipureintro; exact ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩

/-- A settled file of non-empty data is not empty (`boltImage_pos`), so it is `fileHoldsMDurC`. -/
theorem fileHoldsMDurS_C (i : Ino) (D : Data) (hD : D ≠ ∅) :
    fileHoldsMDurS (GF := GF) i D ⊢ fileHoldsMDurC i D := by
  unfold fileHoldsMDurS fileHoldsMDurC
  iintro ⟨%m, %bs, Hm, Hb, %h, Hr⟩
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
  iexists m, bs
  iframe Hm Hb Hr
  ipureintro; exact ⟨h1, h2, h3, h4, boltImage_pos h8 hD, h6, h7, h8, h9⟩

/-- The settled file is a durable one. -/
theorem fileHoldsMDurS_dur (i : Ino) (D : Data) :
    fileHoldsMDurS (GF := GF) i D ⊢ fileHoldsMDur i D := by
  unfold fileHoldsMDurS fileHoldsMDur
  iintro ⟨%m, %bs, Hm, Hb, %h, Hr⟩
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := h
  iexists m, bs
  iframe Hm Hb Hr
  ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩

end dur

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

private theorem fileOkS_mono {Q Q' : OsState → OsState → Prop} {Gd : Option OsFile → Prop} {i : Ino}
    {s : CSt} (hQ : ∀ st st', Q st st' → Q' st st') (h : FileOkS Q' Gd i s) : FileOkS Q Gd i s := by
  intro hcut f hfc hseen
  obtain ⟨st, st', Γb, Γm, Γf, Γt, h1, h2, h3, h4, h5⟩ := hseen
  exact h hcut f hfc ⟨st, st', Γb, Γm, Γf, Γt, h1, h2, h3, hQ _ _ h4, h5⟩

/-- **C-I1's `dbCrash`**: under the crash premise `BoltCrashWhole` for the inode `i0`, the old
generation's record and the crash rest of a crash whose tree names `i0` give the file `i0` holding
`Dl` or `Dn` (whole, with its txid's receipt) at the new generation, `i0` taken: every byte durable
and the size settled, no sync cut and the crash sizes known (`fileHoldsMDurC`, W6), as a crash leaves
every file. The crash invariant
(`csInvIR_crash_keep`, open by the record's half of `bq`) reports a value whose client resource agrees
with the record: its current state is the record's `(Dn, ν)` (the version variable), its previous one's
data is `Dl` or `Dn` (the history's element of `ν - 1`, or the synced mark of `ν` making the previous
state the current one), not `init`; its crash images are good of these (`bDur_okST`) and name no txid
past `ν`, whose receipt the resource holds. -/
theorem boltCrashRec_crash_one {tt : Bool} (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF)
    [sem : @go.Semantics _ L.goose_go_local_context _] (γ : BoltName)
    (i0 : Ino) (Dl Dn : Data) (hQ : ∀ st st', Q st st' → BoltCrashWhole (· = i0) st st')
    (Dx : List Ino) (hi : i0 ∉ Dx) (V' : Hist) (hN : Named V'.now i0) (E : CoPset)
    (hE : (↑(crashN γ.ns) : CoPset) ⊆ E) :
    ⊢ boltCrashRec (hG := ⟨G, L⟩) γ i0 Dl Dn -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dx tt V' ={E}=∗
      ∃ D' : Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ fileHoldsMDurC (hG := ⟨G, L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i0 :: Dx) tt V' := by
  unfold boltCrashRec cRecDef boltStateV boltStateVDef
  iintro ⟨%ν, %c, ⟨Hs, Hbq, Hcp⟩, %hc, #Hinv, #Hreg, Hev⟩ Hr
  obtain ⟨hcgc, hcN, hfs⟩ := hc
  unfold crashPart
  icases Hcp with ⟨%o, #Hro, Hcp⟩
  ihave %ho := cnReg_agree (hG := ⟨G, L⟩) _ (some c.cg) o $$ [Hreg Hro]
  · iframe #
  subst ho
  icases (cpart_some (hG := ⟨G, L⟩) c.cg _ Dn ν).1 $$ Hcp with ⟨Hcv, #Hhe⟩
  rw [← hcgc]
  imod csInvIR_crash_keep Q L L' Dx tt V' c.N i0 c.g c.ga c.gc bCsOk (bR (hG := ⟨G, L⟩) c.cg)
    (fun a fo => FsNoErr → bOkT a fo) E (by rw [hcN]; exact hE) hi
    (fun a s h hcut f hfc hseen hfs' => fileOkS_mono hQ (bDur_okST i0 a s (h hfs')) hcut f hfc hseen)
    _ iprop(ghostVar c.cg.cv (1 : Qp).half.half (Dn, ν) ∗
      (syncedE (hG := ⟨G, L⟩) c.cg ν ∨ ∃ P : Data, histE (hG := ⟨G, L⟩) c.cg (ν - 1) P ∗
        ⌜1 ≤ ν ∧ (P = Dl ∨ P = Dn)⌝))
    (fun a => iprop(⌜treeData a.cur = Dn ∧ a.cur.txid = ν ∧
      (treeData a.prev = Dl ∨ treeData a.prev = Dn) ∧ a.phase ≠ .init⌝ ∗ ⧖ a.cur.txid))
    $$ Hinv Hbq [Hcv Hev] [] Hr with ⟨%a, %fo, %Hfo, ⟨%Ha, #Hrc⟩, Hf, Hr⟩
  · iframe Hcv Hev
  · iintro %a HR ⟨Hcv, Hev⟩
    unfold bR
    icases HR with ⟨Hcv', ⟨%H, %y, Hh, Hy, %Hfacts⟩, #Hrc⟩
    icombine Hcv' Hcv gives %hv
    obtain ⟨hHc, hHp, hHle, hy, hpc, hni⟩ := Hfacts
    have hcur : treeData a.cur = Dn ∧ a.cur.txid = ν := Prod.mk.inj hv.2
    ihave %hprev : ⌜treeData a.prev = Dl ∨ treeData a.prev = Dn⌝ $$ [Hev Hh Hy]
    · icases Hev with (#Hsy | ⟨%P, #HP, %hP⟩)
      · unfold syncedE
        ihave %hl := monoNatLbOwn_valid _ _ _ _ $$ Hy Hsy
        rcases hpc with h | h
        · exfalso; have := hl.2; omega
        · ipureintro; right; rw [h, hcur.1]
      · rcases hpc with h | h
        · unfold histE
          icombine HP Hh gives %hl
          have hk : a.prev.txid = ν - 1 := by omega
          have hHp' := hHp
          rw [hk] at hHp'
          have e : some (treeData a.prev) = some P := hHp'.symm.trans hl
          ipureintro
          rw [Option.some.inj e]; exact hP.2
        · ipureintro; right; rw [h, hcur.1]
    iframe Hrc
    isplitl
    · iframe Hcv'
      iexists H, y; iframe Hh Hy; ipureintro; exact ⟨hHc, hHp, hHle, hy, hpc, hni⟩
    · ipureintro; exact ⟨hcur.1, hcur.2, hprev, hni⟩
  obtain ⟨⟨s, hOk, -⟩, hnm, hgd⟩ := Hfo
  obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hnm hN)
  obtain ⟨hbc, htx⟩ := hgd f rfl hfs f rfl
  obtain ⟨hdc, hdt, hdp, hdi⟩ := Ha
  obtain ⟨hrcpt, hpos⟩ := htx hdi
  -- the data
  obtain ⟨D', hD', hg⟩ : ∃ D', (D' = Dl ∨ D' = Dn) ∧ bGood D' f := by
    unfold bCrash at hbc
    revert hbc hdi
    cases a.phase <;> intro hbc hdi <;> dsimp only at hbc
    · exact ⟨Dn, .inr rfl, hdc ▸ hbc⟩
    · rcases hbc with h | h
      · exact ⟨Dn, .inr rfl, hdc ▸ h⟩
      · exact ⟨treeData a.prev, hdp, h⟩
    · exact absurd rfl hdi
    · exact ⟨Dn, .inr rfl, hdc ▸ hbc⟩
  imodintro
  iexists D'
  iframe Hr
  isplitr
  · ipureintro; exact hD'
  unfold osFileStartO osFileStart
  icases Hf with ⟨Hm', Hb'⟩
  have hfs' : f.size = f.contents.length := (contents_length' f).symm
  unfold fileHoldsMDurC boltImage boltImageRcpt
  iexists initMeta f, f.contents
  iframe Hm' Hb'
  isplitr
  · ipureintro
    refine ⟨rfl, hfs', hfs', hfs', by rw [← hfs']; exact hpos, rfl, ⟨[f.size], rfl, fun x hx => by
      rw [List.mem_singleton] at hx; rw [hx]; exact hfs'⟩, ?_, ?_⟩
    · rw [← hfs']; exact ⟨hg.2.1, hg.1⟩
    · unfold boltMaxMapSize; rw [← hfs']; exact hg.2.2
  unfold fileRcpt
  iright
  iexists a.cur.txid
  iframe Hrc
  ipureintro
  exact hrcpt


/-- **C-I1's `dbCrash` under C★'s scoped premise** (2026-11-29): `boltCrashRec_crash_one` with the crash
premise `BoltCrashDb` (bbolt's premise for the files the crashed tree names `db`) and a crash whose tree names
`i0` `db` (`DbNamed`): the crash rest's premise is narrowed to the crash it records (`crashRest_mono`), where the
premise is `BoltCrashWhole` of `i0`, and widened back after. -/
theorem boltCrashRec_crash {tt : Bool} (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF)
    [sem : @go.Semantics _ L.goose_go_local_context _] (γ : BoltName)
    (i0 : Ino) (Dl Dn : Data) (hQ : ∀ st st', Q st st' → BoltCrashDb st st')
    (Dx : List Ino) (hi : i0 ∉ Dx) (V' : Hist) (hN : DbNamed V'.now i0) (E : CoPset)
    (hE : (↑(crashN γ.ns) : CoPset) ⊆ E) :
    ⊢ boltCrashRec (hG := ⟨G, L⟩) γ i0 Dl Dn -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dx tt V' ={E}=∗
      ∃ D' : Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ fileHoldsMDurC (hG := ⟨G, L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i0 :: Dx) tt V' := by
  have hN' : Named V'.now i0 := by obtain ⟨j, hj⟩ := hN; exact ⟨j, _, hj⟩
  have hQ' : ∀ st st', (Q st st' ∧ DbNamed st'.fs.treeDur i0) → BoltCrashWhole (· = i0) st st' :=
    fun st st' h => boltCrashWhole_anti (fun i hi => hi ▸ h.2) (hQ st st' h.1)
  iintro Hrec Hr
  ihave Hr := crashRest_mono Q (fun st st' => Q st st' ∧ DbNamed st'.fs.treeDur i0) _ _ Dx tt V'
    (fun st st' hq hV => ⟨hq, by subst hV; simpa [Hist.now, Hist.ops, replay] using hN⟩) $$ Hr
  imod (boltCrashRec_crash_one _ L L' γ i0 Dl Dn hQ' Dx hi V' hN' E hE) $$ Hrec Hr
    with ⟨%D', %hD, Hf, Hr⟩
  ihave Hr := crashRest_mono (fun st st' => Q st st' ∧ DbNamed st'.fs.treeDur i0) Q _ _ (i0 :: Dx) tt V'
    (fun st st' hq _ => hq.1) $$ Hr
  imodintro
  iexists D'
  iframe Hf Hr
  ipureintro; exact hD
end crash


end bbolt
end EtcdGrove
end Perennial
