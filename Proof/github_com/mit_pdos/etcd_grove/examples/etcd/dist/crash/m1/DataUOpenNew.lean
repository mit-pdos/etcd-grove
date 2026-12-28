/- Lean-first (no Rocq counterpart).

**Milestone 1, row D3: the crash-mode open at any claim** (etcd-grove-d4 hSC, sub-helper D3b, 2026-12-11), copied
from `robust/DataFirstOpenNew.lean` on `d4-hsc-integ` (#92, bopen, 2026-12-10), which is not on this branch; the lemmas
are rep-independent (no overlay), only renamed into `Skel`:

* `crOutHA` and its lemmas: the claim on `member/snap` after the open's outcome (nothing created, or `db` created at
  `i`; `OpenBackend`'s bbolt `Open` with `O_CREAT`, `bootstrap.go:326` at the fork `ffcd2bf6`), the data directory's
  shape kept, the name pending at the open's inode (I-F: the backend file's name is durable only after
  `syncBackendDir`, `bootstrap.go:332-340`);
* `dbKeepFS_lendCI`, `dbKeepFS_lendO`: the settled row's file as the crash-mode `Open` takes it (I-B);
* `dataOpenUpdC`, `dataOpen0KC`: the open's update and `newFileM` at any claim whose `db` is absent or a file.

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFirstOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust
/-! ## The claim after the open's outcome -/

section pure
variable [GooseExts]

/-- The claim on `js` after the open's outcome `oc` (`crOut`'s): nothing created, or `db` created at `i`. -/
def crOutHA (js : Ino) (hs : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => hs
  | some (x, s, i) => hs.log x (crEnt js go!"db" i s) (<[go!"db" := .file i]> hs.cur)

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

end pure

/-! ## The row's file at `∅`, lent -/

/-! ## The open's update at any claim -/

section modes
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **The first open's update over the store, at any claim** (`dataOpenUpdG` where `db` may be absent: the open creates
it, `crOut`'s `some` outcome; the claim split in halves, code's half the caller's part `qo = some ½` whole, so that the
update's output need not carry a share of the claim): at code's claim `h` on `db` of `J` (the row's: code's rows name
it), an `osAUnc` over the body's half of the claim, the file as a crash leaves it (`openFileC`: nothing at an absent
name) and the payload at `(D, D)`, whose commit hands back the record's handoff and the body's half after the outcome. -/
def dataOpenUpdC (path : GoString) (J : Fs.Ino) (h : Fs.NamesH) (D : backend.Data) (KB : backend.Data → backend.Data → IProp GF)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo gq : GName)
    (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Pn : Fs.NamesH → IProp GF) : IProp GF :=
  onFs iprop(∀ (P : BParams) (W Pk : BNames → IProp GF), Pn h -∗
    Fs.osAUnc iprop(Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ bbolt.openFileC h go!"db" D ∗
        KB D D)
      (fun x : Option (Nat × Nat × Fs.Ino) × Fs.Ino => iprop(⌜crIno go!"db" h x.1 x.2⌝ ∗
        bkRecAt x.2 D KB IC Out gic gout γo gq P W Pk ∗
        crOut J (.only [go!"db"]) go!"db" h (DFrac.own (1 : Qp).half) x.1))
      Qu ((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN))

/-- **`dataOpen0K` at any claim** (the rep-independent part of a crash-mode open whose `db` may be absent): code's half
of the claim is the caller's part (`qo = some ½`), the update the body's half; the directory's side split, half kept
for the closing wand, which joins it with the caller's half after the outcome (`crOut`) into `nameAtFQJ` at the
outcome's inode. The update's output `Qu` gives `A` at that inode. -/
theorem dataOpen0KC (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (J : Fs.Ino) (h : Fs.NamesH)
    (D : backend.Data)
    (KB : backend.Data → backend.Data → IProp GF) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo gq : GName)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (A : Fs.Ino → IProp GF) (Qu Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino, Qu x ⊢ A x.2)
    (hQo : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino,
      A x.2 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare x.2 J) ⊢ Qo x) (Pn : Fs.NamesH → IProp GF) :
    onFs iprop(∃ (R : Fs.Roots) (d b : GoString) (dq : DFrac) (qc : Qp),
        ⌜dataBkPath cfg = child d b ∧ NameOk b ∧
          (h.cur !! b = none ∨ ∃ i, h.cur !! b = some (.file i)) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) ∗
      kbStepI KB IC ∗ kbSyncI KB Out ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard Out ∗ dataOpenUpdC (dataBkPath cfg) J h D KB IC Out gic gout γo gq Qu Pn ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D Qu Qo P W Pk (.crash KB IC Out gic gout γo gq rfl hKBt) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨Hf, -⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  iintro ⟨Hn0, Hstep, Hsync, Hsv, Hso, Hupd⟩ %P %W %Pk
  simp only [newFileM, dataOpenUpdC, onFs_some hfs]
  icases Hn0 with ⟨%R, %dr, %b, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #HPn⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  icases osPathS_dfracHalf R dr dq J $$ Hp with ⟨Hp, Hp2⟩
  icases (osCallPerm_halves (callKey R dr) qc).1 $$ Hc with ⟨Hc, Hc2⟩
  isplitr
  · ipureintro; exact hnf
  isplitr [Hstep Hsync Hsv Hso]
  rotate_left
  · iframe Hstep Hsync Hsv Hso
  iexists J, go!"db", NameSet.only [go!"db"], h, some srvRowShare, (1 : Qp).half
  simp only [osCrOwn, osCrSplit]
  isplitr
  · ipureintro
    refine ⟨by simp [NameSet.Mem], Qp.half_add_half 1, fun J' hJ => ?_⟩
    rcases hi with hi | ⟨i, hi⟩ <;> simp [hi] at hJ
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, dr, dfracHalf dq, qc.half
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  isplitl [Hn]
  · iexact Hn
  isplitl [Hupd]
  · iapply Hupd $$ %P %W %Pk HPn
  iintro %x %oc %hcr HQ Hout
  ihave HW := hQu x $$ HQ
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [osCrOutO, crOut]
    iapply hQo (none, x.2)
    iframe HW
    isimp only [nameAtFQJ, onFs_some hfs]
    iexists R, dr, go!"db", dfracHalf dq, qc.half, h
    iframe Hinv Hsh Hp2 Hc2 Hout
    ipureintro; exact ⟨hpath, hb, hcr, hfit⟩
  · simp only [osCrOutO, crOut]
    icases Hout with ⟨%hc, -, Hout⟩
    simp only [crIno] at hcr
    subst hcr
    iapply hQo (some (y, s, x.2), x.2)
    iframe HW
    isimp only [nameAtFQJ, onFs_some hfs]
    iexists R, dr, go!"db", dfracHalf dq, qc.half, _
    iframe Hinv Hsh Hp2 Hc2 Hout
    ipureintro
    refine ⟨hpath, hb, ?_, hfit⟩
    exact GMap.lookup_insert_eq _ _ _

end modes

end Skel
end etcd_dist
end EtcdGrove
end Perennial
