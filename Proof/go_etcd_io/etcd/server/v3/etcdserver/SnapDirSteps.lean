/-
**The snapshot directory's no-directory fact across the prefix's steps** (F1 option 2, phase B, 2026-12-04; for
`bootstrapSnapDirClean.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapDirClean.lean`). Pure lemmas
about `snap.snapDirOwnAt`'s fact (`Proof/.../api/snap/Defs.lean`): no name of the claim but `.touch` is a directory
after any crash keeping the claim's entries below a committed bound `n`.

* `noDirAt h J n`: the fact, at the claim's directory `J` and history `h`.
* `noDirAt_log`: a logged entry keeps it when no name it writes (but `.touch`) holds a directory right after it
  (an unlink: `noDirAt_log_remove`; a create of `.touch`: `noDirAt_log_touch`).
* `noDirAt_cur`: with the claim's coherence (`HistCoh`), no current entry but `.touch`'s is a directory (what an
  `rmdir` of such a name needs: `wp_osRmdirSN_none`).

Lean-first; defs tier.
-/
module

public import GooseLang.Ext.Fs.TreeSharedCoh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.os.SharedAu
public import Perennial.GooseLang.NotCrashed
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Fs

variable [GooseExts]

/-- **`snap.snapDirOwnAt`'s no-directory fact** at the claim's directory `J`, history `h` and committed bound `n`. -/
def noDirAt (h : NamesH) (J : Ino) (n : Nat) : Prop :=
  ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
    ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Ino, h.valAfter J K b ≠ some (.dir J')

/-- **A logged entry keeps the fact** when every name of the claim but `.touch` it writes holds no directory right
after it (`c`, the claim's names after the entry). -/
theorem noDirAt_log (h : NamesH) (J : Ino) (n x : Nat) (e : LogEntry) (c : Ents) (hh : noDirAt h J n)
    (hc : ∀ b, (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" → e.op.Writes J b →
      ∀ J', c !! b ≠ some (.dir J')) :
    noDirAt (h.log x e c) J n := by
  classical
  intro b hb ht K hK J'
  have hK' : ∀ xe ∈ h.ents, xe.1 < n → K xe.1 :=
    fun xe hxe => hK xe (by simp only [NamesH.log]; exact List.mem_append_left _ hxe)
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hw : K x ∧ e.op.Writes J b
  · rw [if_pos (by simpa using hw)]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    exact hc b hb ht hw.2 J'
  · rw [if_neg (by simpa using hw), List.append_nil]
    exact hh b hb ht K hK' J'

/-- An unlink of the name `b0` keeps the fact: `b0` is gone after it, and it writes nothing else. -/
theorem noDirAt_log_remove (h : NamesH) (J : Ino) (n x : Nat) (b0 : GoString) (nd : Node) (s0 : Nat)
    (c : Ents) (hh : noDirAt h J n) (hc : c !! b0 = none) :
    noDirAt (h.log x ⟨.remove J b0 nd, s0⟩ c) J n := by
  refine noDirAt_log h J n x _ c hh ?_
  intro b _ _ hw J' hcb
  have hb : b = b0 := by
    rcases hw with hw | ⟨_, _, hw⟩
    · simp [MetaOp.slots] at hw; first | exact hw.2 | exact hw
    · cases hw
  subst hb
  rw [hc] at hcb; cases hcb

/-- An entry writing only `.touch` keeps the fact (the fact leaves `.touch` out). -/
theorem noDirAt_log_touch (h : NamesH) (J : Ino) (n x : Nat) (e : LogEntry) (c : Ents) (hh : noDirAt h J n)
    (he : ∀ b, e.op.Writes J b → b = go!".touch") :
    noDirAt (h.log x e c) J n :=
  noDirAt_log h J n x e c hh (fun b _ ht hw => absurd (he b hw) ht)

/-- **No current entry of the claim but `.touch`'s is a directory**: the fact at the crash keeping every entry, with
the claim's coherence. -/
theorem noDirAt_cur (h : NamesH) (J : Ino) (n : Nat) (hh : noDirAt h J n)
    (hcoh : HistCoh h J (.except snap.snapDirNames)) (b : GoString)
    (hb : (NameSet.except snap.snapDirNames).Mem b) (ht : b ≠ go!".touch") (J' : Ino) :
    h.cur !! b ≠ some (.dir J') := by
  rw [← hcoh.2 (fun _ => True) (fun _ _ => trivial) b hb]
  exact hh b hb ht (fun _ => True) (fun _ _ _ => trivial) J'

/-- **`snap.snapDirOwnAt`'s name-length fact** at the claim's directory `J`, history `h` and committed bound `n`: every
name of the claim some crash keeping the committed entries leaves holding something is at most 255 bytes. -/
def shortAt (h : NamesH) (J : Ino) (n : Nat) : Prop :=
  ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b →
    ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255

/-- **A logged entry keeps the length fact** when every name of the claim it writes holding something right after it
is at most 255 bytes. -/
theorem shortAt_log (h : NamesH) (J : Ino) (n x : Nat) (e : LogEntry) (c : Ents) (hh : shortAt h J n)
    (hc : ∀ b, (NameSet.except snap.snapDirNames).Mem b → e.op.Writes J b → c !! b ≠ none → b.length ≤ 255) :
    shortAt (h.log x e c) J n := by
  classical
  intro b hb K hK hne
  have hK' : ∀ xe ∈ h.ents, xe.1 < n → K xe.1 :=
    fun xe hxe => hK xe (by simp only [NamesH.log]; exact List.mem_append_left _ hxe)
  unfold NamesH.valAfter NamesH.log at hne
  simp only [List.filter_append, List.filter_cons, List.filter_nil] at hne
  by_cases hw : K x ∧ e.op.Writes J b
  · rw [if_pos (by simpa using hw)] at hne
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hne
    exact hc b hb hw.2 hne
  · rw [if_neg (by simpa using hw), List.append_nil] at hne
    exact hh b hb K hK' hne

/-- An unlink of the name `b0` keeps the length fact: `b0` is gone after it, and it writes nothing else. -/
theorem shortAt_log_remove (h : NamesH) (J : Ino) (n x : Nat) (b0 : GoString) (nd : Node) (s0 : Nat)
    (c : Ents) (hh : shortAt h J n) (hc : c !! b0 = none) :
    shortAt (h.log x ⟨.remove J b0 nd, s0⟩ c) J n := by
  refine shortAt_log h J n x _ c hh ?_
  intro b _ hw hcb
  have hb : b = b0 := by
    rcases hw with hw | ⟨_, _, hw⟩
    · simp [MetaOp.slots] at hw; first | exact hw.2 | exact hw
    · cases hw
  subst hb
  exact absurd hc hcb

/-- An entry writing only `.touch` keeps the length fact (`.touch` is 6 bytes). -/
theorem shortAt_log_touch (h : NamesH) (J : Ino) (n x : Nat) (e : LogEntry) (c : Ents) (hh : shortAt h J n)
    (he : ∀ b, e.op.Writes J b → b = go!".touch") :
    shortAt (h.log x e c) J n :=
  shortAt_log h J n x e c hh (fun b _ hw _ => by rw [he b hw]; decide)

/-- **Every current entry of the claim has a name of at most 255 bytes**: the length fact at the crash keeping every
entry, with the claim's coherence. -/
theorem shortAt_cur (h : NamesH) (J : Ino) (n : Nat) (hh : shortAt h J n)
    (hcoh : HistCoh h J (.except snap.snapDirNames)) (b : GoString)
    (hb : (NameSet.except snap.snapDirNames).Mem b) (hne : h.cur !! b ≠ none) : b.length ≤ 255 := by
  rw [← hcoh.2 (fun _ => True) (fun _ _ => trivial) b hb] at hne
  exact hh b hb (fun _ => True) (fun _ _ _ => trivial) hne

/-- **The two facts of `snap.snapDirOwnAt` the pinned steps keep**: no directory, and short names. -/
def pinFact (h : NamesH) (J : Ino) (n : Nat) : Prop := noDirAt h J n ∧ shortAt h J n

/-! ### The pinned claim (`snapDirPre` without its leftover file) -/

section pin
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [backend.FsNoErrAll]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
-- (row 6b-2) the caller's publication capability, carried by the prefix's handle
variable {C : IProp GF}
variable [sem : go.Semantics]

/-- The claim's names: every name of the snapshot directory but the canonical ones. -/
abbrev Nsd : NameSet := .except snap.snapDirNames

/-- **The invariant pinned at the claim's directory `J` and history `h`**: `snapDirPre` without the leftover probe
file (`snapDirPre_pin`). -/
def snapPin (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (C : IProp GF) (J : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ γt γk γl γh : GName, inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) ∗
    ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt) ∗ dghostVar γl (DFrac.own (1 : Qp).half) false ∗ snapDirPublish sd J γl C)

theorem snapDirPre_pin (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirPre (GF := GF) sd γd img Rm C ⊣⊢ ∃ J h, snapPin sd γd img Rm C J h ∗ snapTouchOwn h := by
  unfold snapDirPre snapPin
  constructor
  · iintro ⟨%γt, %γk, %γl, %γh, %J, %h, #Hi, Hh, Hl, Ht, Hp⟩
    iexists J, h
    iframe Ht
    iexists γt, γk, γl, γh
    iframe Hi Hh Hl Hp
  · iintro ⟨%J, %h, ⟨%γt, %γk, %γl, %γh, #Hi, Hh, Hl, Hp⟩, Ht⟩
    iexists γt, γk, γl, γh, J, h
    iframe Hi Hh Hl Ht Hp

theorem osN_snapDirN : (↑osN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
  unfold osN snapDirN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot (by decide : "osfs" ≠ "rafthttp_snap_dir") p ⟨hp, h'⟩⟩

theorem osShN_snapDirN' : (↑osShN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
  unfold osShN snapDirN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot (by decide : "osfsShared" ≠ "rafthttp_snap_dir") p ⟨hp, h'⟩⟩

/-- (2026-12-28) `snapPin_open` from the pin alone (the invariant and the pin's half), whoever holds it: a crash restart's
prefix (`snapPin`) or a graceful one's (`snapPinG`, `SnapDirRepin.lean`). -/
theorem snapPinK_open (sd : GoString) (γd γt γk γl γh : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑snapDirN ⊆ E) :
    ⊢ £ 1 -∗ inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) -∗
      ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt) ={E, E \ ↑snapDirN}=∗
      ∃ (R : Roots) (q qc : Qp) (n : Nat), osInv ∗ osSharedInv R ∗ osPathS R sd (DFrac.own q) J ∗
        osCallPerm (callKey R sd) qc ∗ osNames J Nsd (DFrac.own 1) h ∗ osCommitLb n ∗ ⌜pinFact h J n⌝ ∗
        (∀ (h' : NamesH) (q' qc' : Qp), ⌜pinFact h' J n⌝ -∗ osPathS R sd (DFrac.own q') J -∗
          osCallPerm (callKey R sd) qc' -∗ osNames J Nsd (DFrac.own 1) h' ={E \ ↑snapDirN, E}=∗
          ghostVar γh (1 : Qp).half (some (J, h') : SnapPinSt)) := by
  iintro Hlc #Hinv Hh
  imod snapDirInv_acc γh hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later (E := E \ ↑snapDirN) $$ Hlc Hi with Hi
  iunfold snapDirInvK at Hi
  icases Hi with ⟨⟨%J0, %h0, Harm⟩, Hb⟩
  icases Harm with (⟨Hown, Hh0⟩ | ⟨-, -, Hh0, -⟩)
  rotate_left
  · ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hh Hh0
    cases Heq
  ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hh Hh0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj Heq)
  irevert Hown
  unfold snap.snapDirOwnAt
  rw [backend.onFs_eq]
  iintro ⟨%sd0, %R, %q, %qc, %n, %hp, #Hosi, #Hsh, Hp, Hc, Hn, #Hlb, %hnd, %hsh⟩
  have hsd0 : sd0 = sd := by
    have h0' := congrFun hp 0
    unfold snap.snapDBPath at h0'
    exact (List.append_cancel_right h0').symm
  subst sd0
  imodintro
  iexists R, q, qc, n
  iframe Hosi Hsh Hp Hc Hn Hlb
  isplitr
  · ipureintro; exact ⟨hnd, hsh⟩
  iintro %h' %q' %qc' %hnd' Hp Hc Hn
  imod ghostVar_update_halves (some (J, h') : SnapPinSt) γh _ _ $$ Hh Hh0 with ⟨Hh, Hh0⟩
  imod Hclose $$ [Hp Hc Hn Hh0 Hb] with -
  · inext
    iunfold snapDirInvK
    iframe Hb
    iexists J, h'
    ileft
    isplitl [Hp Hc Hn]
    · unfold snap.snapDirOwnAt
      rw [backend.onFs_eq]
      iexists sd, R, q', qc', n
      iframe Hosi Hsh Hp Hc Hn Hlb
      ipureintro; exact ⟨hp, hnd'.1, hnd'.2⟩
    iexact Hh0
  imodintro
  iexact Hh

/-- **Opening the pinned invariant**: the claim at the pinned history `h` (the pin's half agrees, and the prefix's
token excludes the open arm), the directory's spine and call permission at the invariant's fractions, and the
no-directory fact at the invariant's committed bound `n`; closed at any history `h'` keeping the fact, the pin moved
to `h'`, with any fractions of the spine and the call permission. -/
theorem snapPin_open (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑snapDirN ⊆ E) :
    ⊢ £ 1 -∗ snapPin sd γd img Rm C J h ={E, E \ ↑snapDirN}=∗
      ∃ (R : Roots) (q qc : Qp) (n : Nat), osInv ∗ osSharedInv R ∗ osPathS R sd (DFrac.own q) J ∗
        osCallPerm (callKey R sd) qc ∗ osNames J Nsd (DFrac.own 1) h ∗ osCommitLb n ∗ ⌜pinFact h J n⌝ ∗
        (∀ (h' : NamesH) (q' qc' : Qp), ⌜pinFact h' J n⌝ -∗ osPathS R sd (DFrac.own q') J -∗
          osCallPerm (callKey R sd) qc' -∗ osNames J Nsd (DFrac.own 1) h' ={E \ ↑snapDirN, E}=∗
          snapPin sd γd img Rm C J h') := by
  unfold snapPin
  iintro Hlc ⟨%γt, %γk, %γl, %γh, #Hinv, Hh, Hl, Hpub⟩
  imod snapPinK_open sd γd γt γk γl γh img Rm J h E hE $$ Hlc Hinv Hh
    with ⟨%R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hf, Hcl⟩
  imodintro
  iexists R, q, qc, n
  iframe Hos Hsh Hp Hc Hn Hlb
  isplitr; · ipureintro; exact hf
  iintro %h' %q' %qc' %hf' Hp Hc Hn
  imod Hcl $$ %h' %q' %qc' %hf' Hp Hc Hn with Hh
  imodintro
  iexists γt, γk, γl, γh
  iframe Hinv Hh Hl Hpub

/-- **One extension step with the pinned claim** (`wp_au_step`'s shape): the invariant opened around the step (a later
credit for its contents), the step at the claim and the no-directory fact at the invariant's bound `n`; closed at the
step's history `h'`, which must keep the fact; the continuation gets the pin at `h'` and the log's bound `h'.next`
(`osNames_next`). -/
theorem wp_snapPin_step (op : String) [FsRetOp op] (v : val) (sd : GoString) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (J : Ino) (h : NamesH) (Ψ : val → IProp GF) :
    ⊢ £ 1 -∗ snapPin sd γd img Rm C J h -∗
      (∀ (n : Nat), osNames J Nsd (DFrac.own 1) h -∗ ⌜pinFact h J n⌝ -∗
        WP (ExternalOp fsExt.name op (Val v)) @ ((⊤ : CoPset) \ ↑snapDirN) {{ w,
          ∃ (h' : NamesH), ⌜pinFact h' J n⌝ ∗ osNames J Nsd (DFrac.own 1) h' ∗
            (snapPin sd γd img Rm C J h' -∗ osLogLb h'.next -∗ Ψ w) }}) -∗
      WP (ExternalOp fsExt.name op (Val v)) {{ Ψ }} := by
  iintro Hlc Hpin Hk
  iapply (wp_atomic (E1 := ⊤) (E2 := (⊤ : CoPset) \ ↑snapDirN))
  imod snapPin_open sd γd img Rm J h ⊤ (fun _ _ => CoPset.mem_full) $$ Hlc Hpin
    with ⟨%R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hnd, Hcl⟩
  imodintro
  ihave Hwp := Hk $$ %n Hn %hnd
  iapply wp_wand $$ Hwp
  iintro %w ⟨%h', %hnd', Hn, HΨ⟩
  imod osNames_next R J _ _ h' osShN_snapDirN' $$ Hsh Hn with ⟨Hn, #Hnx⟩
  imod Hcl $$ %h' %q %qc %hnd' Hp Hc Hn with Hpin
  imodintro
  iapply HΨ $$ Hpin Hnx

/-- **The directory's spine and call permission out of the pinned invariant** (at the invariant's roots `R`, the
file system's invariants with them), the invariant's own fractions halved, and the log's bound at the pinned
history: what the prefix's steps outside the claim (`Stat`, `CallBegin`, the syncs) use. -/
theorem snapPin_shares (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑snapDirN ⊆ E) (hE' : ↑osShN ⊆ E \ ↑snapDirN) :
    ⊢ £ 1 -∗ snapPin sd γd img Rm C J h ={E}=∗ snapPin sd γd img Rm C J h ∗ osLogLb h.next ∗
      ∃ (R : Roots) (q qc : Qp) (n : Nat), osInv ∗ osSharedInv R ∗ osPathS R sd (DFrac.own q) J ∗
        osCallPerm (callKey R sd) qc ∗ osCommitLb n ∗ ⌜pinFact h J n⌝ := by
  iintro Hlc Hpin
  imod snapPin_open sd γd img Rm J h E hE $$ Hlc Hpin
    with ⟨%R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hnd, Hcl⟩
  imod osNames_next R J _ _ h hE' $$ Hsh Hn with ⟨Hn, #Hnx⟩
  irevert Hp Hc
  rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
  iintro Hp Hc
  icases (osPathS_frac R sd q.half q.half J).1 $$ Hp with ⟨Hp1, Hp2⟩
  icases (osCallPerm_split (callKey R sd) qc.half qc.half).1 $$ Hc with ⟨Hc1, Hc2⟩
  imod Hcl $$ %h %q.half %qc.half %hnd Hp1 Hc1 Hn with Hpin
  imodintro
  iframe Hpin Hnx
  iexists R, q.half, qc.half, n
  iframe Hos Hsh Hp2 Hc2 Hlb
  ipureintro; exact hnd

/-- **The pinned claim's current entries** (`noDirAt_cur`, `shortAt_cur`, with the claim's coherence): no name of it
but `.touch` holds a directory, and every name holding something is at most 255 bytes. -/
theorem snapPin_cur (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑snapDirN ⊆ E) (hE' : ↑osShN ⊆ E \ ↑snapDirN) :
    ⊢ £ 1 -∗ snapPin sd γd img Rm C J h ={E}=∗ snapPin sd γd img Rm C J h ∗
      ⌜(∀ b, Nsd.Mem b → b ≠ go!".touch" → ∀ J', h.cur !! b ≠ some (.dir J')) ∧
        ∀ b, Nsd.Mem b → h.cur !! b ≠ none → b.length ≤ 255⌝ := by
  iintro Hlc Hpin
  imod snapPin_open sd γd img Rm J h E hE $$ Hlc Hpin
    with ⟨%R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hnd, Hcl⟩
  imod osNames_histCoh R J _ _ h hE' $$ Hsh Hn with ⟨Hn, %hcoh⟩
  imod Hcl $$ %h %q %qc %hnd Hp Hc Hn with Hpin
  imodintro
  iframe Hpin
  ipureintro
  exact ⟨fun b hb ht J' => noDirAt_cur h J n hnd.1 hcoh b hb ht J',
    fun b hb hne => shortAt_cur h J n hnd.2 hcoh b hb hne⟩

/-! ### Any pin with an accessor (Data/K1 lead 33, ledger "store-held mode, (d)")

The steps above go through `snapPin_open` only. Stated over any pin `P J h` at a namespace `N` whose opening is
`snapPin_open`'s statement as a crash-token update (`PinOpenLaw`), they serve a claim held by another invariant (the
born store's raw directory, whose invariant has a crashed side) as well as `snapDirN`'s. -/

/-- (I-S; Data/K1 lead 33) **A pin's accessor law**: `snapPin_open`'s statement, at the pin `P` and the namespace `N`,
as a crash-token update (the invariant holding the claim may have a crashed side, which `notCrashed` rules out), with
`N` disjoint from the file system's namespaces (the steps open those inside). -/
def PinOpenLaw (N : Namespace) (sd : GoString) (P : Ino → NamesH → IProp GF) : Prop :=
  (↑osN : CoPset) ⊆ ⊤ \ ↑N ∧ (↑osShN : CoPset) ⊆ ⊤ \ ↑N ∧ ∀ (J : Ino) (h : NamesH) (E : CoPset), ↑N ⊆ E →
    ⊢ £ 1 -∗ P J h -∗ |NC={E, E \ ↑N}=> ∃ (R : Roots) (q qc : Qp) (n : Nat), osInv ∗ osSharedInv R ∗
        osPathS R sd (DFrac.own q) J ∗ osCallPerm (callKey R sd) qc ∗ osNames J Nsd (DFrac.own 1) h ∗
        osCommitLb n ∗ ⌜pinFact h J n⌝ ∗
        (∀ (h' : NamesH) (q' qc' : Qp), ⌜pinFact h' J n⌝ -∗ osPathS R sd (DFrac.own q') J -∗
          osCallPerm (callKey R sd) qc' -∗ osNames J Nsd (DFrac.own 1) h' ={E \ ↑N, E}=∗ P J h')

/-- `snapPin` is a pin (`snapPin_open`). -/
theorem snapPin_openLaw (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    PinOpenLaw snapDirN sd (snapPin sd γd img Rm C) := by
  refine ⟨osN_snapDirN, osShN_snapDirN', ?_⟩
  intro J h E hE
  iintro Hlc Hpin Hnc
  imod snapPin_open sd γd img Rm J h E hE $$ Hlc Hpin with H
  imodintro
  iframe Hnc H

/-- **One extension step with a pinned claim** (`wp_snapPin_step` at any pin). -/
theorem wp_pin_step (op : String) [FsRetOp op] (v : val) (sd : GoString) (N : Namespace)
    (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P)
    (J : Ino) (h : NamesH) (Ψ : val → IProp GF) :
    ⊢ £ 1 -∗ P J h -∗
      (∀ (n : Nat), osNames J Nsd (DFrac.own 1) h -∗ ⌜pinFact h J n⌝ -∗
        WP (ExternalOp fsExt.name op (Val v)) @ ((⊤ : CoPset) \ ↑N) {{ w,
          ∃ (h' : NamesH), ⌜pinFact h' J n⌝ ∗ osNames J Nsd (DFrac.own 1) h' ∗
            (P J h' -∗ osLogLb h'.next -∗ Ψ w) }}) -∗
      WP (ExternalOp fsExt.name op (Val v)) {{ Ψ }} := by
  iintro Hlc Hpin Hk
  iapply (wp_atomic_nc (E1 := ⊤) (E2 := (⊤ : CoPset) \ ↑N) _ _ rfl)
  iintro Hnc
  imod hP.2.2 J h ⊤ (fun _ _ => CoPset.mem_full) $$ Hlc Hpin Hnc
    with ⟨Hnc, %R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hnd, Hcl⟩
  imodintro
  iframe Hnc
  ihave Hwp := Hk $$ %n Hn %hnd
  iapply wp_wand $$ Hwp
  iintro %w ⟨%h', %hnd', Hn, HΨ⟩
  imod osNames_next R J _ _ h' hP.2.1 $$ Hsh Hn with ⟨Hn, #Hnx⟩
  imod Hcl $$ %h' %q %qc %hnd' Hp Hc Hn with Hpin
  imodintro
  iapply HΨ $$ Hpin Hnx

/-- **The directory's spine and call permission out of a pin** (`snapPin_shares` at any pin). -/
theorem pin_shares (sd : GoString) (N : Namespace) (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P)
    (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑N ⊆ E) (hE' : ↑osShN ⊆ E \ ↑N) :
    ⊢ £ 1 -∗ P J h -∗ |NC={E}=> P J h ∗ osLogLb h.next ∗
      ∃ (R : Roots) (q qc : Qp) (n : Nat), osInv ∗ osSharedInv R ∗ osPathS R sd (DFrac.own q) J ∗
        osCallPerm (callKey R sd) qc ∗ osCommitLb n ∗ ⌜pinFact h J n⌝ := by
  iintro Hlc Hpin Hnc
  imod hP.2.2 J h E hE $$ Hlc Hpin Hnc
    with ⟨Hnc, %R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hnd, Hcl⟩
  imod osNames_next R J _ _ h hE' $$ Hsh Hn with ⟨Hn, #Hnx⟩
  irevert Hp Hc
  rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
  iintro Hp Hc
  icases (osPathS_frac R sd q.half q.half J).1 $$ Hp with ⟨Hp1, Hp2⟩
  icases (osCallPerm_split (callKey R sd) qc.half qc.half).1 $$ Hc with ⟨Hc1, Hc2⟩
  imod Hcl $$ %h %q.half %qc.half %hnd Hp1 Hc1 Hn with Hpin
  imodintro
  iframe Hnc Hpin Hnx
  iexists R, q.half, qc.half, n
  iframe Hos Hsh Hp2 Hc2 Hlb
  ipureintro; exact hnd

/-- **A pinned claim's current entries** (`snapPin_cur` at any pin). -/
theorem pin_cur (sd : GoString) (N : Namespace) (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P)
    (J : Ino) (h : NamesH) (E : CoPset) (hE : ↑N ⊆ E) (hE' : ↑osShN ⊆ E \ ↑N) :
    ⊢ £ 1 -∗ P J h -∗ |NC={E}=> P J h ∗
      ⌜(∀ b, Nsd.Mem b → b ≠ go!".touch" → ∀ J', h.cur !! b ≠ some (.dir J')) ∧
        ∀ b, Nsd.Mem b → h.cur !! b ≠ none → b.length ≤ 255⌝ := by
  iintro Hlc Hpin Hnc
  imod hP.2.2 J h E hE $$ Hlc Hpin Hnc
    with ⟨Hnc, %R, %q, %qc, %n, #Hos, #Hsh, Hp, Hc, Hn, #Hlb, %hnd, Hcl⟩
  imod osNames_histCoh R J _ _ h hE' $$ Hsh Hn with ⟨Hn, %hcoh⟩
  imod Hcl $$ %h %q %qc %hnd Hp Hc Hn with Hpin
  imodintro
  iframe Hnc Hpin
  ipureintro
  exact ⟨fun b hb ht J' => noDirAt_cur h J n hnd.1 hcoh b hb ht J',
    fun b hb hne => shortAt_cur h J n hnd.2 hcoh b hb hne⟩

/-- `pin_shares` before a step of a non-value `e` (`wp_ncfupd`). -/
theorem wp_pin_shares (e : Expr) (Φ : val → IProp GF) (he : toVal e = none) (sd : GoString) (N : Namespace)
    (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P) (J : Ino) (h : NamesH) :
    ⊢ £ 1 -∗ P J h -∗
      (P J h -∗ osLogLb h.next -∗
        (∃ (R : Roots) (q qc : Qp) (n : Nat), osInv ∗ osSharedInv R ∗ osPathS R sd (DFrac.own q) J ∗
          osCallPerm (callKey R sd) qc ∗ osCommitLb n ∗ ⌜pinFact h J n⌝) -∗ WP e {{ Φ }}) -∗
      WP e {{ Φ }} := by
  iintro Hlc Hpin Hk
  iapply wp_ncfupd _ _ he
  iintro Hnc
  imod pin_shares sd N P hP J h ⊤ CoPset.subseteq_top hP.2.1 $$ Hlc Hpin Hnc with ⟨Hnc, Hpin, Hlb, Hx⟩
  imodintro
  iframe Hnc
  iapply Hk $$ Hpin Hlb Hx

/-- `pin_cur` before a step of a non-value `e` (`wp_ncfupd`). -/
theorem wp_pin_cur (e : Expr) (Φ : val → IProp GF) (he : toVal e = none) (sd : GoString) (N : Namespace)
    (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P) (J : Ino) (h : NamesH) :
    ⊢ £ 1 -∗ P J h -∗
      (P J h -∗ ⌜(∀ b, Nsd.Mem b → b ≠ go!".touch" → ∀ J', h.cur !! b ≠ some (.dir J')) ∧
        ∀ b, Nsd.Mem b → h.cur !! b ≠ none → b.length ≤ 255⌝ -∗ WP e {{ Φ }}) -∗
      WP e {{ Φ }} := by
  iintro Hlc Hpin Hk
  iapply wp_ncfupd _ _ he
  iintro Hnc
  imod pin_cur sd N P hP J h ⊤ CoPset.subseteq_top hP.2.1 $$ Hlc Hpin Hnc with ⟨Hnc, Hpin, Hx⟩
  imodintro
  iframe Hnc
  iapply Hk $$ Hpin Hx

end pin

end snapSteps
end EtcdGrove
end Perennial

end
