/-
The worlds of the Linux file extension's specs (`Impl.lean`, `Ghost.lean`): the resources of a
generation's ghost state, the invariant of the mapped cells, the steps that leave the tree alone
(`TreeFrame`, the data operations), the world an operation's proof works with and the lifting of a
step (`wp_os_step` for the data operations, `wp_fs_stepM` for every operation, with the tree's
interpretation). The tree's resources are the shared ones (`TreeSharedRes.lean`). Untrusted.

**Resources** (all of the generation's ghost state `gooseOsGS`):
* `osByte i b dq (x, cs)`: byte `b` of the page cache of the file of inode `i` is `x`, and its crash
  candidates are `cs` (a crash leaves it one of their values); fractional. `osBytes i off dq xs`:
  the bytes from `off` on.
* `osMeta i dq m`: the file of inode `i` exists and `m` (`OsMeta`) says what the ghost state knows of
  it. Fractional; a change, a sync and (un)mapping need it whole.
* `osFd fd dq d`: `fd` is open, on the file `d.ino`, with `d`'s access mode; fractional.
* `osInv`: the invariant of the generation's mapped cells; every spec takes it, with `↑osN ⊆ E`.
-/
module

public import GooseLang.Ext.Fs.Cells
public import GooseLang.Ext.Fs.Facts
public import Perennial.Golang.Defn.PostLang
public import Iris.Instances.Lib.Invariants

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode
open goose_heap

/-! ## What the extension holds of the changes in flight -/

section tokres
variable {GF : BundledGFunctors} (hL : OsGS GF)

/-- A byte the client holds a fraction of is under no change in flight: the change would hold all
of it. -/
theorem tokRes_byte_free {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt)
    {i : Ino} {b : Nat} {dq : DFrac} {x : ByteG} (hx : Γb !! (i, b) = some x) :
    ⊢ tokRes hL Γt -∗ gElem hL hL.γb (i, b) dq x -∗ ⌜¬ InflightAt st i b⌝ := by
  iintro Htok Hb
  by_cases hin : InflightAt st i b
  · obtain ⟨t, c, ht, hci, haff⟩ := hin
    obtain ⟨ti, hti, his⟩ := coh_tok hcoh ht
    obtain ⟨f, hf, hb, -⟩ := coh_byte hcoh hx
    obtain ⟨f', hf', -, -, hlen⟩ := hcoh.tok_file t ti hti
    obtain ⟨hino, -, hlo, hhi, -⟩ := his
    rw [← hino, hci, hf] at hf'; cases hf'
    rw [hlo, hhi] at haff
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at haff
    have hk : b - ti.lo < ti.saved.length := by rw [hlen]; omega
    unfold tokRes
    icases BigSepM.bigSepM_lookup (Φ := fun (_t : Nat) (ti : TokInfo) =>
      iprop(gElem hL hL.γm ti.ino (DFrac.own 1) ti.meta ∗
        bytesG hL ti.ino ti.lo (DFrac.own 1) ti.saved))
      hti $$ Htok with ⟨-, Hs⟩
    unfold bytesG
    icases BigSepL.bigSepL_lookup (Φ := fun k (x : ByteG) =>
      gElem hL hL.γb (ti.ino, ti.lo + k) (DFrac.own 1) x) (List.getElem?_eq_getElem hk) $$ Hs with Hs
    rw [show ti.lo + (b - ti.lo) = b by omega, ← hino, hci]
    icases gElem_valid_2 hL _ _ _ _ _ _ $$ Hs Hb with %Hv
    exact absurd (DFrac.valid_own_op Hv.1) (by simp)
  · ipureintro; exact hin

/-- Any fraction of a file's `OsMeta`: no change is in flight on it (a change holds it whole). -/
theorem tokRes_meta_whole {Γt : GMap Nat TokInfo} {i : Ino} {dq : DFrac} {m : OsMeta} :
    ⊢ tokRes hL Γt -∗ gElem hL hL.γm i dq m -∗ ⌜∀ t ti, Γt !! t = some ti → ti.ino ≠ i⌝ := by
  iintro Htok Hm
  iapply pure_forall.2; iintro %t
  iapply pure_forall.2; iintro %ti
  by_cases hti : Γt !! t = some ti
  · by_cases hp : ti.ino = i
    · unfold tokRes
      icases BigSepM.bigSepM_lookup (Φ := fun (_t : Nat) (ti : TokInfo) =>
        iprop(gElem hL hL.γm ti.ino (DFrac.own 1) ti.meta ∗
          bytesG hL ti.ino ti.lo (DFrac.own 1) ti.saved))
        hti $$ Htok with ⟨Hs, -⟩
      rw [hp]
      icases gElem_valid_2 hL _ _ _ _ _ _ $$ Hs Hm with %Hv
      exact absurd (DFrac.valid_own_op Hv.1) (by simp)
    · ipureintro; exact fun _ => hp
  · ipureintro; exact fun h => absurd h hti

end tokres

/-! ## The environment -/

/-- The value of the key `k` in the environment the program was launched with (`OsState.env`, the
extension's `Getenv`, `wp_osGetenv`): the generation's (`OsGS.env`), which the interpretation says
is the state's, the start resources the initial state's, and a crash's the previous generation's. -/
abbrev fsEnv [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [HasExt fsExt]
    {GF : BundledGFunctors} [L : GooseLocalGS GF] (k : GoString) : GoString :=
  (extLocalGS fsExt (L := L)).env k

/-- The entries of the environment the program was launched with (`OsState.environ`, the extension's
`EnvAt`, `wp_osEnvAt`), the generation's; `fsEnv k` is `envOf` of them. -/
abbrev fsEnviron [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [HasExt fsExt]
    {GF : BundledGFunctors} [L : GooseLocalGS GF] : List GoString :=
  (extLocalGS fsExt (L := L)).environ

/-- The environment does not depend on which instance registers the extension: a semantics registered
for it is the registered one (`HasExt.sem_eq`), and the rest is proofs. -/
theorem fsEnv_indep [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
    [L : GooseLocalGS GF] (S S' : ExtSemantics fsExt) (hX : @HasExt _ _ _ fsExt S fs_interp)
    (hX' : @HasExt _ _ _ fsExt S' fs_interp) (k : GoString) :
    @fsEnv _ _ _ S hX GF L k = @fsEnv _ _ _ S' hX' GF L k := by
  have h : S = S' := hX.sem_eq.symm.trans hX'.sem_eq
  subst h
  rfl

/-- **The environment of the generation `L` satisfies `P`**, under every registration of the Linux
extension (all the same, `fsEnv_indep`): binder-free, so that a premise or a postcondition about the
environment (`ETCD_VERIFY` off, no proxy variable set) can be stated in a context that does not fix
the extension; a proof that runs `Getenv` reads it at its own instances (`EnvAll.get`).

**Not for a premise of a trusted statement**: it holds of any `P` when the extension is not registered at `fs_interp`,
and which interpretation (`GooseInterp`) registers it is the proof's choice, not the program's. Use `EnvIs`
(#102, 2026-12-25; `Proof/net/http/EnvAllFree.lean` shows it). -/
def EnvAll [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors} [L : GooseLocalGS GF]
    (P : (GoString → GoString) → Prop) : Prop :=
  ∀ (S : ExtSemantics fsExt) (hX : @HasExt _ _ _ fsExt S fs_interp),
    P (fun k => @fsEnv _ _ _ S hX GF L k)

theorem envAll_of [GooseExts] [GooseSemantics] [GooseInterp] [S : ExtSemantics fsExt]
    [hX : HasExt fsExt] {GF : BundledGFunctors} [L : GooseLocalGS GF]
    {P : (GoString → GoString) → Prop} (h : P (fun k => fsEnv (L := L) k)) : EnvAll (L := L) P := by
  intro S' hX'
  have e : (fun k => @fsEnv _ _ _ S' hX' GF L k) = (fun k => fsEnv (L := L) k) :=
    funext fun k => fsEnv_indep S' S hX' hX k
  rw [e]; exact h

theorem EnvAll.get [GooseExts] [GooseSemantics] [GooseInterp] [S : ExtSemantics fsExt]
    [hX : HasExt fsExt] {GF : BundledGFunctors} [L : GooseLocalGS GF]
    {P : (GoString → GoString) → Prop} (h : EnvAll (L := L) P) : P (fun k => fsEnv (L := L) k) :=
  h S hX

/-- **The environment of the generation `L` satisfies `P`, and the Linux extension is registered** (at its
interpretation `fs_interp`): binder-free, as `EnvAll`, but never true for want of a registration. What a premise about the
environment (`ETCD_VERIFY` off, no proxy variable set) says, above all in a trust-boundary axiom. From
`envIs_of` where the extension is in scope; read with `EnvIs.get`. -/
def EnvIs [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors} [L : GooseLocalGS GF]
    (P : (GoString → GoString) → Prop) : Prop :=
  ∃ (S : ExtSemantics fsExt) (hX : @HasExt _ _ _ fsExt S fs_interp),
    P (fun k => @fsEnv _ _ _ S hX GF L k)

theorem envIs_of [GooseExts] [GooseSemantics] [GooseInterp] [S : ExtSemantics fsExt]
    [hX : HasExt fsExt] {GF : BundledGFunctors} [L : GooseLocalGS GF]
    {P : (GoString → GoString) → Prop} (h : P (fun k => fsEnv (L := L) k)) : EnvIs (L := L) P :=
  ⟨S, hX, h⟩

/-- `EnvIs` is the stronger one. -/
theorem EnvIs.all [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
    [L : GooseLocalGS GF] {P : (GoString → GoString) → Prop} (h : EnvIs (L := L) P) :
    EnvAll (L := L) P := by
  obtain ⟨S, hX, h⟩ := h
  exact envAll_of h

theorem EnvIs.get [GooseExts] [GooseSemantics] [GooseInterp] [S : ExtSemantics fsExt]
    [hX : HasExt fsExt] {GF : BundledGFunctors} [L : GooseLocalGS GF]
    {P : (GoString → GoString) → Prop} (h : EnvIs (L := L) P) : P (fun k => fsEnv (L := L) k) :=
  h.all.get

/-! ## Resources -/

section resources
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- The ghost state of the generation. -/
abbrev gooseOsGS : OsGS GF := extLocalGS fsExt

theorem os_local_ctx_eq (st : OsState) :
    ExtInterp.localCtx (E := fsExt) (extLocalGS fsExt) st ⊣⊢
      iprop(⌜(gooseOsGS (L := L)).environ = st.environ⌝ ∗ osCtx (gooseOsGS (L := L)) st) :=
  .rfl

/-- Byte `b` of the file `i` is `x.1` in the page cache, and its crash candidates are `x.2`. -/
def osByte (i : Ino) (b : Nat) (dq : DFrac) (x : ByteG) : IProp GF :=
  gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γb (i, b) dq x

/-- The bytes of the file `i` from `off` on are `xs`. -/
def osBytes (i : Ino) (off : Nat) (dq : DFrac) (xs : List (ByteG)) : IProp GF :=
  bytesG (gooseOsGS (L := L)) i off dq xs

/-- The file of inode `i` exists, as `m` says. -/
def osMeta (i : Ino) (dq : DFrac) (m : OsMeta) : IProp GF :=
  gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γm i dq m

/-- The fd `fd` is open, as `d` says (a fd is never negative: the extension's `Open` gives a free fd,
`FdFree`, so `Close`'s model can tell an open file from a closed one, fd -1). -/
def osFd (fd : w64) (dq : DFrac) (d : OsFd) : IProp GF :=
  gFdElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γf fd dq d

/-- The change in flight `t`, as `ti` says. -/
def osTok (t : Nat) (ti : TokInfo) : IProp GF :=
  gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γt t (DFrac.own 1) ti

instance osByte_timeless (i : Ino) (b : Nat) (dq : DFrac) (x : ByteG) :
    Timeless (osByte (L := L) i b dq x) := by unfold osByte; infer_instance
instance osMeta_timeless (i : Ino) (dq : DFrac) (m : OsMeta) :
    Timeless (osMeta (L := L) i dq m) := by unfold osMeta; infer_instance
instance osFd_timeless (fd : w64) (dq : DFrac) (d : OsFd) :
    Timeless (osFd (L := L) fd dq d) := by unfold osFd; infer_instance

/-- An open fd is not negative. -/
theorem osFd_nonneg (fd : w64) (dq : DFrac) (d : OsFd) :
    osFd (L := L) fd dq d ⊢ ⌜0 ≤ fd.toInt⌝ := by
  unfold osFd; exact gFdElem_nonneg _ _ _ _ _

theorem osFd_fractional (fd : w64) (d : OsFd) :
    Fractional (fun q : Qp => osFd (L := L) fd (DFrac.own q) d) where
  fractional q1 q2 := by unfold osFd; exact gFdElem_split _ _ _ _ _ _

/-- The namespace of the invariant of the mapped cells. -/
def osN : Namespace := nroot .@ "osfs"

/-- The invariant of the generation's mapped cells: the extension's share of each (`cellsRes`), for
the view the state interpretation's half of the ghost variable names. -/
def osInv : IProp GF :=
  inv osN iprop(∃ (cv : GMap Loc (Option w8 × Bool)) (n : Nat),
    gVar (gooseOsGS (L := L)) (1 : Qp).half (cv, n) ∗ cellsRes cv)

instance osInv_persistent : Persistent (osInv (L := L)) := by unfold osInv; infer_instance

/-- The invariant of the mapped cells, from the start resources' half of its ghost variable. -/
theorem osInv_alloc (E : CoPset) :
    ⊢ gVar (gooseOsGS (L := L)) (1 : Qp).half ((∅ : GMap Loc (Option w8 × Bool)), 0) ={E}=∗
      osInv (L := L) := by
  iintro Hv
  unfold osInv
  iapply inv_alloc
  inext
  iexists ∅, 0
  iframe Hv
  unfold cellsRes; iapply BigSepM.bigSepM_empty.2; iempintro

end resources

/-! ## The steps that leave the tree alone -/

section treeframe

theorem treeFrame_proc (st : OsState) (p : ProcState) (hd : p.dfds = st.proc.dfds)
    (hc : p.calls = st.proc.calls)
    (hfd : ∀ fd, p.fds !! fd ≠ none → st.proc.fds !! fd ≠ none ∨ st.proc.dfds !! fd = none) :
    TreeFrame st (st.setProc p) :=
  ⟨rfl, rfl, rfl, fun _ h => h, rfl, hd, hc, fun _ => Iff.rfl, hfd⟩

theorem treeFrame_setFd (st : OsState) (fd : w64) (d d0 : OsFd) (h0 : st.proc.fds !! fd = some d0) :
    TreeFrame st (st.setFd fd d) := by
  refine treeFrame_proc st _ rfl rfl (fun fd' h => Or.inl ?_)
  by_cases hq : fd = fd'
  · subst hq; rw [h0]; simp
  · have : (<[fd := d]> st.proc.fds) !! fd' ≠ none := h
    rwa [GMap.lookup_insert_ne _ _ hq] at this

/-- A lock call's step leaves the tree alone. -/
theorem treeFrame_lockStep [GooseExts] [GoGlobalContext] {st : OsState} {k : LockKind} {fd : w64}
    {d : OsFd} {req : Option Bool} {nb : Bool} {w e' : Expr} {st' : OsState}
    (hd : st.proc.fds !! fd = some d) (h : LockStep st k fd d req nb w e' st') : TreeFrame st st' := by
  rcases lockStep_cases h with rfl | ⟨x, rfl⟩
  · exact TreeFrame.refl _
  · exact treeFrame_setFd _ _ _ _ hd

theorem treeFrame_inflight (st : OsState) (X : GMap Nat OsChange) :
    TreeFrame st (st.setProc { st.proc with inflight := X }) :=
  treeFrame_proc st _ rfl rfl (fun _ h => Or.inl h)

theorem treeFrame_maps (st : OsState) (X : GMap Loc OsMap) (M : GMap Loc MapDesc := st.proc.mapDesc) :
    TreeFrame st (st.setProc { st.proc with maps := X, mapDesc := M }) :=
  treeFrame_proc st _ rfl rfl (fun _ h => Or.inl h)

theorem treeFrame_fds_delete (st : OsState) (fd : w64) (M : GMap Loc MapDesc := st.proc.mapDesc) :
    TreeFrame st (st.setProc { st.proc with fds := GMap.delete fd st.proc.fds, mapDesc := M }) := by
  refine treeFrame_proc st _ rfl rfl (fun fd' h => Or.inl ?_)
  intro h'; apply h; show (GMap.delete fd st.proc.fds) !! fd' = none
  rw [GMap.lookup_delete_iff]; split
  · rfl
  · exact h'

theorem treeFrame_setFile (st : OsState) (i : Ino) (f f0 : OsFile) (hf : st.file i = some f0) :
    TreeFrame st (st.setFile i f) := by
  refine ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl, fun k => ?_, fun _ h => Or.inl h⟩
  rw [GMap.mem_iff, GMap.mem_iff]
  show ((<[i := f]> st.fs.files) !! k).isSome = true ↔ (st.fs.files !! k).isSome = true
  by_cases he : i = k
  · subst he; rw [GMap.lookup_insert]
    have : st.fs.files !! i = some f0 := hf
    simp [this]
  · rw [GMap.lookup_insert_ne _ _ he]

theorem treeFrame_stampFile (st : OsState) (i : Ino) (g : Nat → OsFile) (f0 : OsFile)
    (hf : st.file i = some f0) : TreeFrame st (st.stampFile i g) := by
  refine ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl, fun k => ?_, fun _ h => Or.inl h⟩
  rw [GMap.mem_iff, GMap.mem_iff]
  show ((<[i := g (st.fs.stamp + 1)]> st.fs.files) !! k).isSome = true ↔
    (st.fs.files !! k).isSome = true
  by_cases he : i = k
  · subst he; rw [GMap.lookup_insert]
    have : st.fs.files !! i = some f0 := hf
    simp [this]
  · rw [GMap.lookup_insert_ne _ _ he]

theorem treeFrame_addInflight (st : OsState) (t : Nat) (c : OsChange) :
    TreeFrame st (st.addInflight t c) :=
  treeFrame_inflight st _

theorem treeFrame_doneInflight (st : OsState) (t : Nat) : TreeFrame st (st.doneInflight t) :=
  treeFrame_inflight st _

/-- The operations that leave the tree alone: the data operations, on fds and their files. -/
def DataOp (o : String) : Prop :=
  o ∈ ["PRead", "PWriteStart", "PWriteFinish", "Fstat", "FtruncateStart", "FtruncateFinish",
    "Fsync", "Flock", "Close", "Mmap", "Munmap", "FdKind", "FallocStart", "FallocFinish",
    "FallocKeep", "OfdLock", "Madvise", "WriteEmpty"]

open Classical in
theorem dataOp_ne_outClose {o : String} (ho : DataOp o) : o ≠ "OutClose" := by
  simp only [DataOp, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> decide

/-- Every step of a data operation leaves the tree alone. -/
theorem treeFrame_data [GooseExts] [GoGlobalContext] {o : String} (ho : DataOp o) {v : val}
    {st st' : OsState} {e' : Expr} (h : IsFsStep o v st e' st') : TreeFrame st st' := by
  simp only [DataOp, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · -- PRead
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl, -⟩ := h; exact TreeFrame.refl _
  · -- PWriteStart
    obtain ⟨_, _, _, d, f, t, -, -, -, -, -, hf, -, -, -, h1, -⟩ := h
    rw [h1]; exact (treeFrame_stampFile _ _ _ f hf).trans (treeFrame_addInflight _ _ _)
  · -- PWriteFinish
    obtain ⟨t, c, off, data, f, k, e, -, -, -, hf, -, -, -, -, h1, -⟩ := h
    rw [h1]; exact (treeFrame_doneInflight st t).trans (treeFrame_setFile _ _ _ f hf)
  · -- Fstat
    obtain ⟨_, _, _, -, -, -, rfl, -⟩ := h; exact TreeFrame.refl _
  · -- FtruncateStart
    obtain ⟨_, _, t, d, f, -, -, -, -, -, hf, -, -, h1, -⟩ := h
    rw [h1]; exact (treeFrame_stampFile _ _ _ f hf).trans (treeFrame_addInflight _ _ _)
  · -- FtruncateFinish
    obtain ⟨t, c, sz, f, -, -, -, hf, hres⟩ := h
    have h0 := treeFrame_doneInflight st t
    have h1 := h0.trans (treeFrame_setFile _ c.ino (f.land c c.hi c.target) f hf)
    rcases hres with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl | ⟨-, rfl⟩⟩
    · exact h1
    · exact h0
    · exact h1
  · -- Fsync
    obtain ⟨fd, d, f, -, -, hf, hres⟩ := h
    rcases hres with ⟨rfl, -⟩ | ⟨-, -, -, -, rfl⟩
    · exact treeFrame_setFile _ _ _ f hf
    · exact TreeFrame.refl _
  · -- Flock
    obtain ⟨_, _, _, _, _, -, hd, -, hl⟩ := h; exact treeFrame_lockStep hd hl
  · -- Close
    obtain ⟨fd, _, _, -, -, rfl, -⟩ := h; exact treeFrame_fds_delete _ _ _
  · -- Mmap
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, hres⟩ := h
    rcases hres with ⟨_, -, -, -, rfl, -⟩ | ⟨_, -, rfl, -⟩
    · exact treeFrame_maps _ _ _
    · exact TreeFrame.refl _
  · -- Munmap
    obtain ⟨_, _, _, _, -, -, -, -, hres⟩ := h
    rcases hres with ⟨rfl, -⟩ | ⟨_, -, -, rfl | rfl⟩
    · exact treeFrame_maps _ _ _
    · exact TreeFrame.refl _
    · exact treeFrame_maps _ _ _
  · -- FdKind
    obtain ⟨_, -, rfl, -⟩ := h; exact TreeFrame.refl _
  · -- FallocStart
    obtain ⟨_, _, _, t, d, f, -, -, -, -, -, -, hf, -, -, h1, -⟩ := h
    rw [h1]; exact (treeFrame_stampFile _ _ _ f hf).trans (treeFrame_addInflight _ _ _)
  · -- FallocFinish
    obtain ⟨t, c, sz, f, -, -, -, hf, hres⟩ := h
    have h0 := treeFrame_doneInflight st t
    rcases hres with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl | ⟨-, w, -, -, rfl⟩⟩
    · exact h0.trans (treeFrame_setFile _ _ _ f hf)
    · exact h0
    · exact h0.trans (treeFrame_setFile _ _ _ f hf)
  · -- FallocKeep
    obtain ⟨_, _, _, _, d, -, -, -, -, -, rfl, -⟩ := h; exact TreeFrame.refl _
  · -- OfdLock
    obtain ⟨_, _, _, _, _, -, hd, -, -, -, -, hl⟩ := h; exact treeFrame_lockStep hd hl
  · -- Madvise
    obtain ⟨_, _, _, _, -, -, rfl, -⟩ := h; exact TreeFrame.refl _
  · -- WriteEmpty
    obtain ⟨_, _, -, rfl, -⟩ := h; exact TreeFrame.refl _

/-- `treeFrame_data` for any step (`mmap`'s step to itself changes nothing). -/
theorem treeFrame_dataF [GooseExts] [GoGlobalContext] {o : String} (ho : DataOp o) {v : val}
    {h : GMap Loc (NonAtomic val)} {st st' : OsState} {e' : Expr} {h' : GMap Loc (NonAtomic val)}
    (hs : FsStep o v h st () e' h' st' ()) : TreeFrame st st' := by
  rcases fsStep_cases hs with hs | rfl
  · exact treeFrame_data ho hs
  · exact TreeFrame.refl _

end treeframe

/-! ## The step of an operation -/

/-- An `Open` step on a path of the roots' trees is not its outside case. -/
theorem open_inTree [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] {st : OsState} {e' : Expr}
    {st' : OsState} {k : Nat} {p : GoString} {fl : w64} {A : Prop}
    (h : A ∨ OpenOutside (PairV (osTokV k) (PairV (#p) (#fl))) st e' st') (hp : st.TreePath p) : A := by
  rcases h with h | ⟨p', fl', t, start, hv, hn, -⟩
  · exact h
  · injection hv with hv1 hv2
    injection hv2 with hv3 hv4
    cases go.intoVal_inj hv3
    exact absurd hp hn

section step
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- What an operation's proof works with of the files: the state, its ghost maps, what the extension
holds of each change in flight, the invariant's share of the mapped cells, and the heap. -/
def osWorld (st : OsState) (Γb : GMap (Ino × Nat) (ByteG))
    (Γm : GMap Ino OsMeta) (Γf : GMap w64 OsFd) (Γt : GMap Nat TokInfo)
    (h : GMap Loc (NonAtomic val)) : IProp GF :=
  iprop(⌜OsWf st ∧ OsCoh st Γb Γm Γf Γt⌝ ∗
    gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γb Γb ∗ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γm Γm ∗
    gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γf Γf ∗ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γt Γt ∗
    tokRes (gooseOsGS (L := L)) Γt ∗ cellsRes (cellView st) ∗ naHeapCtx tls h)

/-- **The lifting of any step of a data operation, `mmap`'s step to itself included**
(`MmapStall`): as `wp_os_stepX`, over `FsStep` (not only the steps that return), with the masks
of the step: the files' world is handed over at `E \ ↑osN`, the step taken at `∅` (so the proof
may open other invariants across it, and close them again when the step does not return). -/
theorem wp_os_stepXF (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (hE : ↑osN ⊆ E) (ho : DataOp o) (hl : ¬ LockOp o := by simp [LockOp])
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗
      (∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h ={E \ ↑osN, ∅}=∗
        ⌜∃ e' h' st', FsStep o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStep o v h st () e' h' st' () ∧
            ExtSemantics.step (E := fsExt) GoLocalContext.typeFns o v h st () e' h' st' ()⌝ ={∅, E \ ↑osN}=∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗ WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv HF
  iapply wp_extStep o v Φ hv
  iintro %h %σ %g Hheap Hl -
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  unfold osInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%cv, %n, Hv', Hcells⟩
  icases gVar_agree _ _ _ _ _ $$ Hv Hv' with %Heq
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  imod HF $$ %σ %Γb %Γm %Γf %Γt %h [HAb HAm HAf HAt Htok Hcells Hheap] with ⟨%Hex, Hcont⟩
  · unfold osWorld; iframe; ipureintro; exact Hwc
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e', h', st', Hst⟩ := Hex
    exact FsSemOk.step_ex _ _ _ _ g _ _ _ ()
      (fun _ _ _ _ _ h1 h2 => mapsTo_unique Hwc.1 h1 h2) Hst
  inext
  iintro %e' %h' %σ' %g' %Hst -
  have Hst2 := And.intro (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst hn) Hst
  have Hst := Hst2.1
  imod Hcont $$ %e' %h' %σ' %Hst2 with ⟨%Γb', %Γm', %Γf', %Γt', Hw, Hwp⟩
  unfold osWorld
  icases Hw with ⟨%Hwc', HAb, HAm, HAf, HAt, Htok, Hcells, Hheap⟩
  imod gVar_update _ _ _ (cellView σ', GMap.size σ'.proc.inflight) $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv' Hcells] with -
  · inext; iexists (cellView σ'), (GMap.size σ'.proc.inflight); iframe
  imod ofdCtx_stepF _ Hst (dataOp_ne_outClose ho) $$ Hof with Hof
  ihave Hlk := lockCtx_frame _ (fsStep_lockFrame Hst hl) $$ Hlk
  imodintro
  iframe Hheap Hwp
  isplitl [HAb HAm HAf HAt Htok Hv Hns Hof Hlk]
  · iapply (os_local_ctx_eq σ').mpr
    isplitl []
    · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
    unfold osCtx osCtxF
    isplitl [HAb HAm HAf HAt Htok Hv]
    · iexists Γb', Γm', Γf', Γt'
      iframe
      ipureintro; exact Hwc'
    iframe Hof Hlk
    · iapply treeCtx_frame _ (treeFrame_dataF ho Hst) $$ Hns
  · have : (ExtInterp.globalCtx (E := fsExt) (extGlobalGS fsExt) g' : IProp GF) =
        iprop(True) := rfl
    rw [this]; itrivial

/-- `wp_os_step`, whose continuation also gets the semantics' own step (which may say more
than `FsStep`: `fsSemWithS`'s premise on steps, `FsStepSat`).

The lifting of a data operation `o`: from the files' world before the step, the step exists, and
every step leads to a world after it, and the rest of the program. The tree is left alone
(`treeFrame_data`). -/
theorem wp_os_stepX (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (hE : ↑osN ⊆ E) (ho : DataOp o) (hl : ¬ LockOp o := by simp [LockOp])
    (hM : o ≠ "Mmap" := by decide)
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗
      (∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h ==∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV o v h st () e' h' st' () ∧
            ExtSemantics.step (E := fsExt) GoLocalContext.typeFns o v h st () e' h' st' ()⌝ ==∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗ WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv HF
  iapply wp_extStep o v Φ hv
  iintro %h %σ %g Hheap Hl -
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  unfold osInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%cv, %n, Hv', Hcells⟩
  icases gVar_agree _ _ _ _ _ $$ Hv Hv' with %Heq
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  imod HF $$ %σ %Γb %Γm %Γf %Γt %h [HAb HAm HAf HAt Htok Hcells Hheap] with ⟨%Hex, Hcont⟩
  · unfold osWorld; iframe; ipureintro; exact Hwc
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E \ ↑osN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isplitr
  · ipureintro
    obtain ⟨e', h', st', Hst⟩ := Hex
    exact FsSemOk.step_ex _ _ _ _ g _ _ _ ()
      (fun _ _ _ _ _ h1 h2 => mapsTo_unique Hwc.1 h1 h2) (Or.inl Hst)
  inext
  iintro %e' %h' %σ' %g' %Hst -
  have Hst2 := And.intro (fsStepV_of_ne hM (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst hn)) Hst
  have Hst := Hst2.1
  imod Hclose2
  imod Hcont $$ %e' %h' %σ' %Hst2 with ⟨%Γb', %Γm', %Γf', %Γt', Hw, Hwp⟩
  unfold osWorld
  icases Hw with ⟨%Hwc', HAb, HAm, HAf, HAt, Htok, Hcells, Hheap⟩
  imod gVar_update _ _ _ (cellView σ', GMap.size σ'.proc.inflight) $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv' Hcells] with -
  · inext; iexists (cellView σ'), (GMap.size σ'.proc.inflight); iframe
  imod ofdCtx_step _ Hst.1 (dataOp_ne_outClose ho) $$ Hof with Hof
  ihave Hlk := lockCtx_frame _ (isFsStep_lockFrame Hst.1 hl) $$ Hlk
  imodintro
  iframe Hheap Hwp
  isplitl [HAb HAm HAf HAt Htok Hv Hns Hof Hlk]
  · iapply (os_local_ctx_eq σ').mpr
    isplitl []
    · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
    unfold osCtx osCtxF
    isplitl [HAb HAm HAf HAt Htok Hv]
    · iexists Γb', Γm', Γf', Γt'
      iframe
      ipureintro; exact Hwc'
    iframe Hof Hlk
    · iapply treeCtx_frame _ (treeFrame_data ho Hst.1) $$ Hns
  · have : (ExtInterp.globalCtx (E := fsExt) (extGlobalGS fsExt) g' : IProp GF) =
        iprop(True) := rfl
    rw [this]; itrivial

/-- The lifting of a data operation `o`: from the files' world before the step, the step exists, and
every step leads to a world after it, and the rest of the program. The tree is left alone
(`treeFrame_data`). -/
theorem wp_os_step (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (hE : ↑osN ⊆ E) (ho : DataOp o) (hl : ¬ LockOp o := by simp [LockOp])
    (hM : o ≠ "Mmap" := by decide)
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗
      (∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h ==∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV o v h st () e' h' st' ()⌝ ==∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗ WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv HF
  iapply wp_os_stepX o v Φ hv hE ho hl hM hn $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  imod HF $$ %st %Γb %Γm %Γf %Γt %h Hw with ⟨%Hex, Hc⟩
  imodintro
  isplitr
  · ipureintro; exact Hex
  inext
  iintro %e' %h' %st' %Hst
  iapply Hc $$ %e' %h' %st' %Hst.1

/-- **A stalled call never returns**: `stallLoop` only steps to itself, so its weakest
precondition holds of any postcondition, with no resource (Löb induction). -/
theorem wp_stallLoop (Φ : val → IProp GF) : ⊢ WP stallLoop @ s; E {{ Φ }} := by
  have hx : Language.PureExec ((LitV LitUnit : val).isPanic = false) 1 (stallLoop : Expr) stallLoop :=
    pure_beta (.BNamed "f") .BAnon (App (Var "f") (Val (LitV LitUnit))) (LitV LitUnit)
  iloeb as IH
  iapply (wp_pure_step_later (Hexec := hx) rfl)
  inext
  iintro _
  iexact IH

/-- **`wp_extStep` with the crash token** (`Perennial`'s `wp_extStep`, whose update before the step
also receives the generation's `notCrashed` and gives it back): what a step that opens an invariant
or atomic update guarded by `notCrashed` (`osAUnc`) inside it needs. -/
theorem wp_extStepNC {X : GooseExt} [ExtSemantics X] [I : ExtInterp X] [hX : HasExt X]
    (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false) :
    (∀ h σ g, notCrashed (GF := GF) -∗ naHeapCtx tls h -∗ I.localCtx (extLocalGS X) σ -∗
      I.globalCtx (extGlobalGS X) g ={E,∅}=∗ notCrashed (GF := GF) ∗
      ⌜∃ e' h' σ' g', ExtSemantics.step GoLocalContext.typeFns o v h σ g e' h' σ' g'⌝ ∗
      ▷ ∀ e' h' σ' g', ⌜ExtSemantics.step GoLocalContext.typeFns o v h σ g e' h' σ' g'⌝ -∗
        £ 1 ={∅,E}=∗
        naHeapCtx tls h' ∗ I.localCtx (extLocalGS X) σ' ∗ I.globalCtx (extGlobalGS X) g' ∗
        WP e' @ s; E {{ Φ }})
    ⊢ WP (ExternalOp X.name o (Val v)) @ s; E {{ Φ }} := by
  have hnc : redexKind (ExternalOp X.name o (Val v)) = .plain := rfl
  have hnu : ∀ p, ¬ Unwinds (ExternalOp X.name o (Val v)) p := by not_unwinds
  iintro H
  iapply wp_lift_base_step (rfl : toVal (ExternalOp X.name o (Val v)) = none)
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  rcases σ₁ with ⟨σ₁, c⟩
  icases (goose_bstateInterp_eq σ₁ c ns (obs ++ obs') nt).1 $$ Hσ with ⟨Hσ, Hc, Ht, Hnc⟩
  icases (goose_stateInterp_eq σ₁ ns (obs ++ obs') nt).mp $$ Hσ with
    ⟨Hheap, Hext, Hgs, %Hlctx, Hgext, Hproph⟩
  icases HasExt.localCtx_acc (X := X) _ $$ Hext with ⟨Hl, Hlclose⟩
  icases HasExt.globalCtx_acc (X := X) _ $$ Hgext with ⟨Hg, Hgclose⟩
  imod H $$ %σ₁.1.heap %(hX.mem.get σ₁.1.world) %(hX.mem.get σ₁.2.globalWorld) Hnc Hheap Hl Hg
    with ⟨Hnc, %Hred, H⟩
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e', h', σ', g', Hst⟩ := Hred
    exact goose_baseReducible_of hnc hnu ⟨[], e', _, [], BaseStep.ExternalOpS _ _ _ _ σ₁ _
      ((extStep_named _ _ _ _ _).2 ⟨h', σ', g', by rw [Hlctx]; exact (HasExt.step_iff ..).2 Hst,
        rfl⟩)⟩
  inext
  iintro %e₂ %s₂ %eₜ %Hstep Hcred
  obtain ⟨σ₂, rfl, Hstep'⟩ := (boundedBaseStep_plain hnc).1 Hstep
  replace Hstep' := baseStep_of_headStep hnu Hstep'
  cases Hstep' with
  | ExternalOpS _ _ _ _ _ _ Hst =>
  obtain ⟨h', σ', g', Hst', rfl⟩ := (extStep_named _ _ _ _ _).1 Hst
  rw [Hlctx] at Hst'
  imod H $$ %e₂ %h' %σ' %g' %((HasExt.step_iff ..).1 Hst') Hcred with ⟨Hheap, Hl, Hg, Hwp⟩
  imodintro
  iframe Hwp
  isplitl [Hheap Hl Hg Hlclose Hgclose Hgs Hproph Hc Ht Hnc]
  · iapply (goose_bstateInterp_eq _ c _ _ _).2
    iframe Hc Ht Hnc
    iapply (goose_stateInterp_eq _ _ _ _).mpr
    dsimp only [List.nil_append]
    iframe Hheap Hgs Hproph
    isplitl [Hl Hlclose]
    · iapply Hlclose $$ Hl
    isplitr
    · ipureintro; exact Hlctx
    iapply Hgclose $$ Hg
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- **The lifting of a data operation that may stall** (`StallOp`: a `pwrite`, `ftruncate` or
`fallocate` end): as `wp_os_stepX`, the continuation also given a stall (`FsSelfStep`: the program
then `stallLoop`, the world unchanged; `wp_stallLoop`). An accessor `A` (an invariant or atomic
update, opened with the generation's `notCrashed`) is opened from `E` to `Ei` around the step and
closed by the continuation (`|={Ei, E}=>`): on a value it commits, on a stall it aborts, the
precondition intact since nothing changed (`notes/wal-hdl-room.md`, decision (a)). A stalling call
is not atomic (`wp_atomic`), so the opening has to be inside the step. -/
theorem wp_os_stepXS (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (Ei : CoPset) (A : IProp GF)
    (hE : ↑osN ⊆ Ei) (ho : DataOp o) (hl : ¬ LockOp o := by simp [LockOp])
    (hM : o ≠ "Mmap" := by decide) :
    ⊢ osInv (L := L) -∗
      (notCrashed (GF := GF) -∗ |={E, Ei}=> notCrashed (GF := GF) ∗ A) -∗
      (A -∗ ∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h ==∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜(FsStepV o v h st () e' h' st' () ∨ FsSelfStep o v h st e' h' st') ∧
            ExtSemantics.step (E := fsExt) GoLocalContext.typeFns o v h st () e' h' st' ()⌝ ==∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗
            |={Ei, E}=> WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv Hacc HF
  iapply wp_extStepNC o v Φ hv
  iintro %h %σ %g Hnc Hheap Hl -
  imod Hacc $$ Hnc with ⟨Hnc, HA⟩
  ihave HF := HF $$ HA
  iframe Hnc
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  unfold osInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%cv, %n, Hv', Hcells⟩
  icases gVar_agree _ _ _ _ _ $$ Hv Hv' with %Heq
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  imod HF $$ %σ %Γb %Γm %Γf %Γt %h [HAb HAm HAf HAt Htok Hcells Hheap] with ⟨%Hex, Hcont⟩
  · unfold osWorld; iframe; ipureintro; exact Hwc
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ Ei \ ↑osN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isplitr
  · ipureintro
    obtain ⟨e', h', st', Hst⟩ := Hex
    exact FsSemOk.step_ex _ _ _ _ g _ _ _ ()
      (fun _ _ _ _ _ h1 h2 => mapsTo_unique Hwc.1 h1 h2) (Or.inl Hst)
  inext
  iintro %e' %h' %σ' %g' %Hst -
  have Hor := (FsSemOk.step_or_self _ _ _ _ _ _ _ _ _ Hst).imp_left
    (fun hs => fsStepV_of_ne hM hs (by rintro rfl; simp_all [DataOp]))
  have Hst2 := And.intro Hor Hst
  imod Hclose2
  imod Hcont $$ %e' %h' %σ' %Hst2 with ⟨%Γb', %Γm', %Γf', %Γt', Hw, Hwp⟩
  unfold osWorld
  icases Hw with ⟨%Hwc', HAb, HAm, HAf, HAt, Htok, Hcells, Hheap⟩
  imod gVar_update _ _ _ (cellView σ', GMap.size σ'.proc.inflight) $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv' Hcells] with -
  · inext; iexists (cellView σ'), (GMap.size σ'.proc.inflight); iframe
  rcases Hor with Hs | ⟨-, -, -, rfl⟩
  · imod ofdCtx_step _ Hs.1 (dataOp_ne_outClose ho) $$ Hof with Hof
    ihave Hlk := lockCtx_frame _ (isFsStep_lockFrame Hs.1 hl) $$ Hlk
    imod Hwp
    imodintro
    iframe Hheap Hwp
    isplitl [HAb HAm HAf HAt Htok Hv Hns Hof Hlk]
    · iapply (os_local_ctx_eq σ').mpr
      isplitl []
      · ipureintro; first | exact HenvL | (rw [isFsStep_env Hs.1]; exact HenvL)
      unfold osCtx osCtxF
      isplitl [HAb HAm HAf HAt Htok Hv]
      · iexists Γb', Γm', Γf', Γt'
        iframe
        ipureintro; exact Hwc'
      iframe Hof Hlk
      · iapply treeCtx_frame _ (treeFrame_data ho Hs.1) $$ Hns
    · have : (ExtInterp.globalCtx (E := fsExt) (extGlobalGS fsExt) g' : IProp GF) =
          iprop(True) := rfl
      rw [this]; itrivial
  · imod Hwp
    imodintro
    iframe Hheap Hwp
    isplitl [HAb HAm HAf HAt Htok Hv Hns Hof Hlk]
    · iapply (os_local_ctx_eq σ').mpr
      isplitl []
      · ipureintro; exact HenvL
      unfold osCtx osCtxF
      isplitl [HAb HAm HAf HAt Htok Hv]
      · iexists Γb', Γm', Γf', Γt'
        iframe
        ipureintro; exact Hwc'
      iframe Hof Hlk Hns
    · have : (ExtInterp.globalCtx (E := fsExt) (extGlobalGS fsExt) g' : IProp GF) =
          iprop(True) := rfl
      rw [this]; itrivial

/-- `wp_os_step` for an operation that may stall (`wp_os_stepXS`): the continuation is also given a
stall (`FsSelfStep`), where it gives the world back unchanged with `wp_stallLoop`; with an accessor
opened around the step, from `E` to `Ei` (as `wp_os_stepXS`). -/
theorem wp_os_stepS (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (Ei : CoPset) (A : IProp GF)
    (hE : ↑osN ⊆ Ei) (ho : DataOp o) (hl : ¬ LockOp o := by simp [LockOp])
    (hM : o ≠ "Mmap" := by decide) :
    ⊢ osInv (L := L) -∗
      (notCrashed (GF := GF) -∗ |={E, Ei}=> notCrashed (GF := GF) ∗ A) -∗
      (A -∗ ∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h ==∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV o v h st () e' h' st' () ∨ FsSelfStep o v h st e' h' st'⌝ ==∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗
            |={Ei, E}=> WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv Hacc HF
  iapply wp_os_stepXS o v Φ hv Ei A hE ho hl hM $$ Hinv Hacc
  iintro HA %st %Γb %Γm %Γf %Γt %h Hw
  imod HF $$ HA %st %Γb %Γm %Γf %Γt %h Hw with ⟨%Hex, Hc⟩
  imodintro
  isplitr
  · ipureintro; exact Hex
  inext
  iintro %e' %h' %st' %Hst
  iapply Hc $$ %e' %h' %st' %Hst.1

/-- A step's accessor that opens nothing (`Ei = E`): the caller's precondition `P` and commit `Q`,
with an abort that drops `P` (the shape of a stall-aware spec's accessor, `wp_osPWriteFinishKG`). -/
theorem acc_trivial (P Q : IProp GF) :
    ⊢ P -∗ Q -∗ (notCrashed (GF := GF) -∗ |={E, E}=> notCrashed (GF := GF) ∗ P ∗
      ((P ={E, E}=∗ True) ∧ Q)) := by
  iintro HP HQ Hnc
  imodintro
  iframe Hnc HP
  isplit
  · iintro -; imodintro; itrivial
  · iexact HQ

/-- An accessor's commit on a value arm: closing it gives the value's WP. -/
theorem wp_value_acc {Ei : CoPset} (Φ : val → IProp GF) (v : val) :
    (|={Ei, E}=> Φ v) ⊢ |={Ei, E}=> WP (Val v) @ s; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply wp_value'
  iexact H

/-- `wp_os_stepL`, whose continuation also gets the semantics' own step (as `wp_os_stepX`: what a
premise on steps says of it, `FsStepSat`). -/
theorem wp_os_stepLX (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (hE : ↑osN ⊆ E) (ho : DataOp o) (hM : o ≠ "Mmap" := by decide)
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗
      (∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h -∗ lockCtx (gooseOsGS (L := L)) st ==∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV o v h st () e' h' st' () ∧
            ExtSemantics.step (E := fsExt) GoLocalContext.typeFns o v h st () e' h' st' ()⌝ ==∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗ lockCtx (gooseOsGS (L := L)) st' ∗
            WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv HF
  iapply wp_extStep o v Φ hv
  iintro %h %σ %g Hheap Hl -
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  unfold osInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%cv, %n, Hv', Hcells⟩
  icases gVar_agree _ _ _ _ _ $$ Hv Hv' with %Heq
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  imod HF $$ %σ %Γb %Γm %Γf %Γt %h [HAb HAm HAf HAt Htok Hcells Hheap] Hlk with ⟨%Hex, Hcont⟩
  · unfold osWorld; iframe; ipureintro; exact Hwc
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E \ ↑osN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isplitr
  · ipureintro
    obtain ⟨e', h', st', Hst⟩ := Hex
    exact FsSemOk.step_ex _ _ _ _ g _ _ _ ()
      (fun _ _ _ _ _ h1 h2 => mapsTo_unique Hwc.1 h1 h2) (Or.inl Hst)
  inext
  iintro %e' %h' %σ' %g' %Hst -
  have Hst2 := And.intro (fsStepV_of_ne hM (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst hn)) Hst
  have Hst := Hst2.1
  imod Hclose2
  imod Hcont $$ %e' %h' %σ' %Hst2 with ⟨%Γb', %Γm', %Γf', %Γt', Hw, Hlk, Hwp⟩
  unfold osWorld
  icases Hw with ⟨%Hwc', HAb, HAm, HAf, HAt, Htok, Hcells, Hheap⟩
  imod gVar_update _ _ _ (cellView σ', GMap.size σ'.proc.inflight) $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv' Hcells] with -
  · inext; iexists (cellView σ'), (GMap.size σ'.proc.inflight); iframe
  imod ofdCtx_step _ Hst.1 (dataOp_ne_outClose ho) $$ Hof with Hof
  imodintro
  iframe Hheap Hwp
  isplitl [HAb HAm HAf HAt Htok Hv Hns Hof Hlk]
  · iapply (os_local_ctx_eq σ').mpr
    isplitl []
    · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
    unfold osCtx osCtxF
    isplitl [HAb HAm HAf HAt Htok Hv]
    · iexists Γb', Γm', Γf', Γt'
      iframe
      ipureintro; exact Hwc'
    iframe Hof Hlk
    · iapply treeCtx_frame _ (treeFrame_data ho Hst.1) $$ Hns
  · have : (ExtInterp.globalCtx (E := fsExt) (extGlobalGS fsExt) g' : IProp GF) =
        iprop(True) := rfl
    rw [this]; itrivial

/-- The lifting of a lock call or `Close` (`LockOp`), a data operation: as `wp_os_step`, with the
locks' interpretation (`lockCtx`) handed to the step's proof and back. -/
theorem wp_os_stepL (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (hE : ↑osN ⊆ E) (ho : DataOp o) (hM : o ≠ "Mmap" := by decide)
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗
      (∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h -∗ lockCtx (gooseOsGS (L := L)) st ==∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV o v h st () e' h' st' ()⌝ ==∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗ lockCtx (gooseOsGS (L := L)) st' ∗
            WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv HF
  iapply wp_os_stepLX o v Φ hv hE ho hM hn $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw Hlk
  imod HF $$ %st %Γb %Γm %Γf %Γt %h Hw Hlk with ⟨%Hex, Hc⟩
  imodintro
  isplitr
  · ipureintro; exact Hex
  inext
  iintro %e' %h' %st' %Hst
  iapply Hc $$ %e' %h' %st' %Hst.1

/-- `wp_fs_stepM`, whose continuation also gets the semantics' own step (which may say more than
`FsStepV`: `fsSemWithS`'s premise on steps, `FsStepSat`; session S3d). -/
theorem wp_fs_stepMX (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (hE : ↑osN ⊆ E) (hO : o ≠ "OutClose" := by decide) (hl : ¬ LockOp o := by simp [LockOp])
    (hM : o ≠ "Mmap" := by decide)
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗
      (∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h -∗ treeCtx (gooseOsGS (L := L)) st
        ={E \ ↑osN, ∅}=∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV o v h st () e' h' st' () ∧
            ExtSemantics.step (E := fsExt) GoLocalContext.typeFns o v h st () e' h' st' ()⌝ ={∅, E \ ↑osN}=∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗
            treeCtx (gooseOsGS (L := L)) st' ∗ WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv HF
  iapply wp_extStep o v Φ hv
  iintro %h %σ %g Hheap Hl -
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  unfold osInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%cv, %n, Hv', Hcells⟩
  icases gVar_agree _ _ _ _ _ $$ Hv Hv' with %Heq
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  imod HF $$ %σ %Γb %Γm %Γf %Γt %h [HAb HAm HAf HAt Htok Hcells Hheap] Hns with ⟨%Hex, Hcont⟩
  · unfold osWorld; iframe; ipureintro; exact Hwc
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e', h', st', Hst⟩ := Hex
    exact FsSemOk.step_ex _ _ _ _ g _ _ _ ()
      (fun _ _ _ _ _ h1 h2 => mapsTo_unique Hwc.1 h1 h2) (Or.inl Hst)
  inext
  iintro %e' %h' %σ' %g' %Hst -
  have Hst2 := And.intro (fsStepV_of_ne hM (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst hn)
    (by rintro rfl; obtain ⟨_, _, _, hx, -, -⟩ := Hex; simp [IsFsStep] at hx)
    (by rintro rfl; obtain ⟨_, _, _, hx, -, -⟩ := Hex; simp [IsFsStep] at hx)) Hst
  have Hst := Hst2.1
  imod Hcont $$ %e' %h' %σ' %Hst2 with ⟨%Γb', %Γm', %Γf', %Γt', Hw, Hn, Hwp⟩
  unfold osWorld
  icases Hw with ⟨%Hwc', HAb, HAm, HAf, HAt, Htok, Hcells, Hheap⟩
  imod gVar_update _ _ _ (cellView σ', GMap.size σ'.proc.inflight) $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv' Hcells] with -
  · inext; iexists (cellView σ'), (GMap.size σ'.proc.inflight); iframe
  imod ofdCtx_step _ Hst.1 hO $$ Hof with Hof
  ihave Hlk := lockCtx_frame _ (isFsStep_lockFrame Hst.1 hl) $$ Hlk
  imodintro
  iframe Hheap Hwp
  isplitl [HAb HAm HAf HAt Htok Hv Hn Hof Hlk]
  · iapply (os_local_ctx_eq σ').mpr
    isplitl []
    · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
    unfold osCtx osCtxF
    iframe Hn Hof Hlk
    iexists Γb', Γm', Γf', Γt'
    iframe
    ipureintro; exact Hwc'
  · have : (ExtInterp.globalCtx (E := fsExt) (extGlobalGS fsExt) g' : IProp GF) =
        iprop(True) := rfl
    rw [this]; itrivial

/-- **The lifting of any operation, in either mode**: from the files' world and the tree's whole
interpretation before the step (the shared mode's invariant may be opened across it: the mask goes
to `∅` and back), the step exists, and every step leads to a world and an interpretation after it,
and the rest of the program. -/
theorem wp_fs_stepM (o : String) (v : val) (Φ : val → IProp GF) (hv : v.isPanic = false)
    (hE : ↑osN ⊆ E) (hO : o ≠ "OutClose" := by decide) (hl : ¬ LockOp o := by simp [LockOp])
    (hM : o ≠ "Mmap" := by decide)
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗
      (∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h -∗ treeCtx (gooseOsGS (L := L)) st
        ={E \ ↑osN, ∅}=∗
        ⌜∃ e' h' st', FsStepV o v h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV o v h st () e' h' st' ()⌝ ={∅, E \ ↑osN}=∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗
            treeCtx (gooseOsGS (L := L)) st' ∗ WP e' @ s; E {{ Φ }}) -∗
      WP (ExternalOp fsExt.name o (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv HF
  iapply wp_fs_stepMX o v Φ hv hE hO hl hM hn $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw Ht
  imod HF $$ %st %Γb %Γm %Γf %Γt %h Hw Ht with ⟨%Hex, Hc⟩
  imodintro
  isplitr
  · ipureintro; exact Hex
  inext
  iintro %e' %h' %st' %Hst
  iapply Hc $$ %e' %h' %st' %Hst.1

end step

/-! ## The files' part of a tree step -/

/-- `st'` has `st`'s files, fds, changes in flight and mappings. -/
def FilesSame (st st' : OsState) : Prop :=
  st'.fs.files = st.fs.files ∧ st'.proc.fds = st.proc.fds ∧
    st'.proc.inflight = st.proc.inflight ∧ st'.proc.maps = st.proc.maps ∧ st'.fs.stamp = st.fs.stamp

theorem filesSame_refl (st : OsState) : FilesSame st st := ⟨rfl, rfl, rfl, rfl, rfl⟩

section filesSame
variable {st st' : OsState} (h : FilesSame st st')
include h

theorem filesSame_file : ∀ i, st'.file i = st.file i := by
  intro i; simp [OsState.file, h.1]

theorem filesSame_size : ∀ i, st'.size i = st.size i := by
  intro i; simp [OsState.size, filesSame_file h]

theorem filesSame_inflightAt : ∀ i b, InflightAt st' i b = InflightAt st i b :=
  inflightAt_congr h.2.2.1

theorem osWf_filesSame (hw : OsWf st) : OsWf st' := by
  have hf := filesSame_file h
  obtain ⟨h1, h2, h3, h4, hstamp⟩ := h
  refine ⟨fun fd d hd => ?_, fun b m hm => ?_, fun b1 m1 b2 m2 hm1 hm2 => ?_, fun t c ht => ?_,
    fun t1 c1 t2 c2 ht1 ht2 => ?_, fun i f hfi => ?_, fun i f b p hfi => ?_⟩
  · rw [h2] at hd; rw [hf]; exact hw.fds fd d hd
  · rw [h4] at hm; rw [hf]; exact hw.maps b m hm
  · rw [h4] at hm1 hm2; exact hw.maps_disj b1 m1 b2 m2 hm1 hm2
  · rw [h3] at ht; rw [hf]; exact hw.infl t c ht
  · rw [h3] at ht1 ht2; exact hw.infl_one t1 c1 t2 c2 ht1 ht2
  · rw [hf] at hfi; exact hw.sizes i f hfi
  · rw [hf] at hfi; rw [hstamp]; exact hw.stamps i f b p hfi

theorem metaOk_filesSame {i : Ino} {m : OsMeta} {f : OsFile} (hm : MetaOk st i m f) :
    MetaOk st' i m f :=
  hm.transfer h.2.2.2.1 h.2.2.1

theorem osCoh_filesSame {Γb Γm Γf Γt} (hc : OsCoh st Γb Γm Γf Γt) : OsCoh st' Γb Γm Γf Γt := by
  have hf := filesSame_file h
  have hmk : ∀ i m f, MetaOk st i m f → MetaOk st' i m f := fun _ _ _ hm => metaOk_filesSame h hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => by rw [h1]; exact hc.meta_dom i, fun i m hm => ?_, fun i b x hx => ?_,
    fun i f b hfi hb => ?_, by rw [h2]; exact hc.fds, fun t => by rw [h3]; exact hc.toks t,
    fun t ti c hti hc' => by rw [h3] at hc'; exact hc.tok_is t ti c hti hc', hc.tok_meta,
    fun t ti hti => ?_, fun t ti hti => ?_,
    fun i m c hm hc' => by rw [h5]; exact hc.cut_le i m c hm hc'⟩
  · obtain ⟨f, hfi, hmo⟩ := hc.meta_some i m hm
    exact ⟨f, by rw [h1]; exact hfi, hmk _ _ _ hmo⟩
  · obtain ⟨f, hfi, hb, hx⟩ := hc.bytes i b x hx
    exact ⟨f, by rw [hf]; exact hfi, hb, hx⟩
  · rw [hf] at hfi; exact hc.bytes_full i f b hfi hb
  · rw [hf]; exact hc.tok_file t ti hti
  · rw [hf]; exact hc.tok_cand t ti hti

theorem cellView_filesSame (hw : OsWf st) : cellView st' = cellView st :=
  cellView_congr hw (osWf_filesSame h hw) h.2.2.2.1
    (fun i => by rw [filesSame_file h]) h.2.2.1

end filesSame

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
attribute [local instance] Classical.propDecidable

theorem cells_same {st st' : OsState} {h h' : GMap Loc (NonAtomic val)} (hwf : OsWf st)
    (hwf' : OsWf st') (hr : HeapRendered st st' h h') (hfr : MapsFresh st st' h)
    (hm : st'.proc.maps = st.proc.maps) (hcv : cellView st' = cellView st) :
    naHeapCtx tls h ∗ cellsRes (GF := GF) (cellView st) ⊢ |==>
      (naHeapCtx tls h' ∗ cellsRes (cellView st')) := by
  iintro ⟨Hσ, Hc⟩
  imod cells_step st st' h h' [] ∅ ∅ hwf hwf' hr hfr (fun b m h => by rw [hm] at h; exact .inr h)
    List.nodup_nil (fun _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun _ _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun l _ => by rw [hcv]) $$ [Hσ Hc] with ⟨Hσ, Hc, -⟩
  · iframe; unfold halves; iapply BigSepM.bigSepM_empty.2; iempintro
  imodintro; iframe

/-- The files' world after a step that leaves them alone. -/
theorem osWorld_filesSame {st st' : OsState} {Γb Γm Γf Γt} {h h' : GMap Loc (NonAtomic val)}
    (hs : FilesSame st st') (hr : HeapRendered st st' h h') (hfr : MapsFresh st st' h) :
    osWorld (L := L) st Γb Γm Γf Γt h ⊢ |==> osWorld (L := L) st' Γb Γm Γf Γt h' := by
  unfold osWorld
  iintro ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  have hwf' := osWf_filesSame hs hwf
  imod cells_same hwf hwf' hr hfr hs.2.2.2.1 (cellView_filesSame hs hwf) $$ [Hσ Hcells]
    with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iframe
  ipureintro; exact ⟨hwf', osCoh_filesSame hs hcoh⟩

/-- A step that leaves the files alone exists from any heap the cells' view agrees with. -/
theorem step_filesSame {st st' : OsState} {h : GMap Loc (NonAtomic val)} (hwf : OsWf st)
    (hs : FilesSame st st')
    (Hag : ∀ l x, cellView st !! l = some x → ∃ m, h !! l = some (m, toCellVal x.1)) :
    MapsFresh st st' h ∧ HeapRendered st st' h h :=
  ⟨mapsFresh_same hs.2.2.2.1,
    heapRendered_same (osWf_filesSame hs hwf) hs.2.2.2.1 (cellView_filesSame hs hwf) Hag⟩

end specs

end Fs
end Perennial
