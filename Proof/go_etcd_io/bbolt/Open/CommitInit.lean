/-
**The crash-mode `Open`'s commit point for a file it creates** (B7, step D; `Open.spec` (crash mode)'s absent
name; Lean-first, no Rocq counterpart). When the name `Open` opens is absent, `os.OpenFile` creates the
file, and a crash right after the create may leave the name naming the new empty file durably: so the
caller's atomic update commits at the create step (inside `os.OpenFile.specCreateS`'s update, where the
new file's `OsMeta` is handed over, `crMeta`). `open_alloc_init` is the ghost part of that commit: the
new, empty file into its crash invariant at phase `init` (`bfile_alloc_init`, value `initA`), the
database's names allocated at `init`'s committed state `initC` (`openNames`), and the crash record of the
empty data, `boltCrashRec ⟨mkGs B, N, B.lvl, path⟩ i ∅ ∅` (at version `initC.txid`, its evidence the synced mark),
with the client's half of the committed data; `Open` keeps the writer's share while `init` runs
(`bFileI`), which `DB.init.specC` takes.
-/
module

public import Proof.go_etcd_io.bbolt.Open.Commit
public import Proof.go_etcd_io.bbolt.Open.InitRedo
public import Proof.go_etcd_io.bbolt.Inv.BFileInit
public import Proof.os.OpenFileTruncLemmas
public import Spec.os.OpenFileS
public import Spec.go_etcd_io.bbolt.ApiOpen
import all Spec.go_etcd_io.bbolt.Api
import all Spec.go_etcd_io.bbolt.ApiCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section pure
variable [GooseExts]

/-- **A created file meets `init`'s facts** (`InitOk`): it is empty, its `OsMeta` (`newMeta`) knows
zeros from 0 on, and its crash sizes are 0. -/
theorem bCsOk_initA_new [ExtSemantics fsExt] : bCsOk initA ⟨newMeta, [], 0, 0, .idle⟩ := by
  intro _
  refine ⟨⟨rfl, trivial, Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
  show InitOk ⟨newMeta, [], 0, 0, .idle⟩
  have hcz : ∀ b, crashCands ⟨newMeta, [], 0, 0, .idle⟩ b = some [((0 : w8), 0)] := by
    intro b
    · have hsz : newMeta.size = 0 := rfl
      have hpe : pageEnd newFile.size = 0 := by
        show pageEnd 0 = 0
        decide
      have ht : tailMap newFile !! b = none := by
        rw [tailMap_lookup, hpe]
        simp
      show baseCands ⟨newMeta, [], 0, 0, .idle⟩ b = some [((0 : w8), 0)]
      unfold baseCands
      split
      · rename_i h
        exact absurd h (by simp only [hsz]; omega)
      · show OsMeta.pc (initMeta newFile) b = some [((0 : w8), 0)]
        unfold OsMeta.pc initMeta
        simp only [ht, hpe, Nat.zero_le, if_true]
  refine ⟨fun b _ => ⟨_, hcz b, fun q hq => ?_⟩, ?_, Nat.zero_le _, .inl fun b _ c hc q hq => ?_⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    exact .inl rfl
  · intro b x hx
    simp at hx
  · rw [hcz b] at hc; cases hc
    simp only [List.mem_singleton] at hq
    subst hq; rfl

end pure

section commit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A file to initialize into its crash invariant at phase `init`, the database named, the record
of the empty data** (see the file header): a created file, or an existing one `needsInit` will
re-initialize, given its init facts. -/
theorem open_alloc_initG (N : Namespace) (lv : Nat) (path : GoString) (i : Ino) (m : OsMeta) (xs : List ByteG)
    (E : CoPset) (hfs : FsNoErr) (hl : xs.length = m.size) (hcut : m.cut = none)
    (hok : bCsOk initA ⟨m, xs, 0, 0, .idle⟩) :
    ⊢ ⧖ initC.txid -∗ osMeta (GF := GF) i (DFrac.own 1) m -∗ osBytes i 0 (DFrac.own 1) xs ={E}=∗
      ∃ (B : BNs) (c : CsN), ⌜c.gc = B.bq ∧ c.N = crashN N ∧ B.lvl = lv⌝ ∗
        bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
        bFileI { path := path, ino := i, cs := some c } c m xs ∗
        openNames B initC ∗ boltStateDef B (1 : Qp).half (treeData initC) ∗
        boltCrashRec ⟨mkGs B, N, B.lvl, path⟩ i ∅ ∅ := by
  iintro #Hrc Hm Hb
  imod ghostVar_alloc (GF := GF) () with ⟨%γbq, Hbq⟩
  imod bfile_alloc_init path i γbq (crashN N) m xs E hl hcut hok hfs $$ Hm Hb Hrc
    with ⟨%c, %hc, #Hci, Hfi, Hcv, #Hh, #Hsy⟩
  imod dghostVar_alloc (GF := GF) (some c.cg) with ⟨%gcn, Hreg⟩
  imod dghostVar_persist gcn 1 (some c.cg) $$ Hreg with #Hreg
  imod openNames_alloc (GF := GF) γbq gcn lv initC E with ⟨%B, %HB, Hnames, Hst⟩
  obtain ⟨hBbq, hBcn, hBl⟩ := HB
  rw [← hBbq, ← hBcn]
  have hcgc : c.gc = B.bq := hc.1.trans hBbq.symm
  icases (ghostVar_split_half B.st _ _).1 $$ Hst with ⟨Hst1, Hst2⟩
  icases (ghostVar_split_half B.bq 1 ()).1 $$ Hbq with ⟨Hbq1, Hbq2⟩
  icases (ghostVar_split_half c.cg.cv _ _).1 $$ Hcv with ⟨Hcv1, Hcv2⟩
  ihave #Hinv := (show bCsInv (GF := GF) { path := path, ino := i, cs := some c } ⊢
      csInvIR c.N i c.g c.ga c.gc bCsOk (bR c.cg) from by unfold bCsInv; exact .rfl) $$ Hci
  ihave Hrec : boltCrashRec (GF := GF) ⟨mkGs B, N, B.lvl, path⟩ i ∅ ∅ $$ [Hst1 Hbq1 Hcv1]
  · unfold boltCrashRec boltStateV boltStateVDef cRecDef
    rw [bnsOf_mkGs]
    iexists initC.txid, c
    rw [← initC_treeData]
    iframe Hst1 Hbq1
    isplitl [Hcv1]
    · unfold crashPart
      iexists (some c.cg)
      unfold cnReg
      iframe Hreg
      iapply (cpart_some c.cg _ _ _).2
      iframe Hcv1; iframe Hh
    isplitr
    · ipureintro; exact ⟨hcgc, hc.2, hfs⟩
    isplitr
    · iexact Hinv
    isplitr
    · unfold cnReg; iexact Hreg
    ileft; iexact Hsy
  imodintro
  iexists B, c
  isplitr
  · ipureintro; exact ⟨hcgc, hc.2, hBl⟩
  iframe Hci Hfi Hnames Hrec
  isplitr
  · unfold cnReg; iexact Hreg
  unfold boltStateDef boltStateVDef
  iexists initC.txid
  iframe Hst2 Hbq2
  unfold crashPart
  iexists (some c.cg)
  unfold cnReg
  iframe Hreg
  iapply (cpart_some c.cg _ _ _).2
  iframe Hcv2; iframe Hh

/-- **The created file into its crash invariant** (`open_alloc_initG` of the empty file). -/
theorem open_alloc_init (N : Namespace) (lv : Nat) (path : GoString) (i : Ino) (E : CoPset) (hfs : FsNoErr) :
    ⊢ ⧖ initC.txid -∗ osMeta (GF := GF) i (DFrac.own 1) newMeta ={E}=∗
      ∃ (B : BNs) (c : CsN), ⌜c.gc = B.bq ∧ c.N = crashN N ∧ B.lvl = lv⌝ ∗
        bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
        bFileI { path := path, ino := i, cs := some c } c newMeta [] ∗
        openNames B initC ∗ boltStateDef B (1 : Qp).half (treeData initC) ∗
        boltCrashRec ⟨mkGs B, N, B.lvl, path⟩ i ∅ ∅ := by
  iintro #Hrc Hm
  ihave Hb : osBytes (GF := GF) i 0 (DFrac.own 1) [] $$ []
  · iapply osBytes_nil
  iapply open_alloc_initG N lv path i newMeta [] E hfs rfl rfl bCsOk_initA_new $$ Hrc Hm Hb

end commit

section au
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [os.Assumptions]

/-- **What `Open` holds once it created the file of inode `i`** (the caller's update committed at the
create): the created file in its crash invariant at phase `init` (`bFileI`), the database's names at
`initC`, the client's half of the empty data and the caller's `Q γ i`. -/
def openCreatedI (N : Namespace) (lv : Nat) (path : GoString) (D : Data) (Q : BoltName → Ino → IProp GF)
    (i : Ino) : IProp GF :=
  iprop(∃ (B : BNs) (c : CsN), ⌜c.gc = B.bq ∧ c.N = crashN N ∧ D = ∅ ∧ B.lvl = lv⌝ ∗
      bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
      bFileI { path := path, ino := i, cs := some c } c newMeta [] ∗
      openNames B initC ∗ boltStateDef B (1 : Qp).half (treeData initC) ∗ Q ⟨mkGs B, N, B.lvl, path⟩ i)

/-- **What `Open` holds after `os.OpenFile`'s update over an absent name committed** (the outcome
`o`): nothing after an outcome without a create (an error: the caller's update dropped); after the
create of the inode `i`, `openCreatedI`. -/
def openCreated (N : Namespace) (lv : Nat) (path : GoString) (D : Data) (Q : BoltName → Ino → IProp GF) :
    Option (Nat × Nat × Ino) → IProp GF
  | none => iprop(True)
  | some (_, _, i) => openCreatedI N lv path D Q i

/-- **What the crash-mode `Open` holds of the file `i` it opened**: the caller's update over the
file as a crash leaves it (`fileHoldsMDurCI`, through any `P` that gives it), not yet committed (`open_commitC` commits it;
an `osAUnc`, B4-R (C1′): opened with the generation's token, `osAUnc_au`), or the created file
(`openCreatedI`: the update committed at the create). -/
def openedC (N : Namespace) (lv : Nat) (path : GoString) (D : Data) (Q : BoltName → Ino → IProp GF) (i : Ino) :
    IProp GF :=
  iprop((∃ (P Xf : IProp GF) (E : CoPset), ⌜E ⊆ (⊤ : CoPset) \ ↑N⌝ ∗ ⌜P ⊢ fileHoldsMDurCI (GF := GF) i D⌝ ∗
      osAUnc iprop(Xf ∗ P) (fun γ : BoltName => iprop(⌜γ.ns = N⌝ ∗ boltCrashRec γ i D D ∗ Xf))
        (fun γ => Q γ i) E) ∨
    openCreatedI N lv path D Q i)

/-- **The crash-mode `Open`'s file after its commit point**, of `OsMeta` `m` and bytes `xs`: idle
at a committed state `C` of `D` (a file `needsInit` keeps, `open_commitC`), or at phase `init` a file
`needsInit` re-initializes (`initRedo`: the created empty file, or a partly initialized one; `D`
empty); with the database's names `B` at the state the invariant is at. -/
def openStC (D : Data) (p : BFile) (c : CsN) (B : BNs) (m : OsMeta) (xs : List ByteG) : IProp GF :=
  iprop((∃ C : CommitSt, ⌜openOK C D m xs ∧ 8192 ≤ m.size ∧ m.size < 2 ^ 62 ∧ m.size % 4096 = 0 ∧
        m.size ≤ 0xFFFFFFFFFFFF ∧ m.lo = m.size ∧ m.hi = m.size ∧ ¬ initRedo (xs.map Prod.fst)⌝ ∗
      bMeta p C [] m ∗ bBytes p 0 (DFrac.own 1) xs ∗ ⧖ C.txid ∗ openNames B C ∗
      boltStateDef B (1 : Qp).half (treeData C)) ∨
    (⌜D = ∅ ∧ initRedo (xs.map Prod.fst) ∧ m.size ≤ 16384⌝ ∗ bFileI p c m xs ∗ openNames B initC ∗
      boltStateDef B (1 : Qp).half (treeData initC)))

/-- **`openStC`'s file read**: a fraction of the `OsMeta` and bbolt's share of the bytes, given back. -/
theorem openStC_acc (D : Data) (p : BFile) (c : CsN) (hc : p.cs = some c) (B : BNs) (m : OsMeta)
    (xs : List ByteG) :
    openStC (GF := GF) D p c B m xs ⊢ ∃ qm : Qp, osMeta p.ino (DFrac.own qm) m ∗
      osBytes p.ino 0 (p.dq (DFrac.own 1)) xs ∗
      (osMeta p.ino (DFrac.own qm) m -∗ osBytes p.ino 0 (p.dq (DFrac.own 1)) xs -∗
        openStC D p c B m xs) := by
  unfold openStC
  iintro (⟨%C, %hC, Hm, Hb, #Hrc, Hn, Hs⟩ | ⟨%hD, Hfi, Hn, Hs⟩)
  · icases bMeta_osMeta p C [] m $$ Hm with ⟨%qm, Hfm, Hmb⟩
    icases (bBytes_os p 0 (DFrac.own 1) xs).1 $$ Hb with ⟨Hxs, Hgh⟩
    iexists qm
    iframe Hfm Hxs
    iintro Hfm Hxs
    ileft
    iexists C
    ihave Hm := Hmb $$ Hfm
    ihave Hb := (bBytes_os p 0 (DFrac.own 1) xs).2 $$ [Hxs Hgh]
    · iframe
    iframe Hm Hb Hrc Hn Hs
    ipureintro; exact hC
  · have hdq : p.dq (DFrac.own 1) = DFrac.own (1 : Qp).half := by unfold BFile.dq; rw [hc]; rfl
    rw [hdq]
    unfold bFileI
    icases Hfi with ⟨⟨Htok, Hfm, %hlo⟩, Hxs, Ha, Hg, %hf⟩
    iexists (1 : Qp).half
    iframe Hfm Hxs
    iintro Hfm Hxs
    iright
    iframe Hn Hs
    isplitr
    · ipureintro; exact hD
    unfold csOwnIL csOwnL
    isplitl [Htok Hfm]
    · iframe Htok Hfm
      ipureintro; exact hlo
    iframe Hxs Ha Hg
    ipureintro; exact hf

/-- **The crash-mode `Open`'s commit point for an existing file** (B7; see `Open/Commit.lean`'s
header): the caller's atomic update over the file `i` as a crash leaves it (`fileHoldsMDurCI`: a settled
durable database, or a partly initialized durable file of the empty data), opened and committed at
`⊤`. The file goes into bbolt's crash invariant as `needsInit` will treat it (`initRedo`, its converse
condition): re-initialized, at phase `init` (`open_alloc_initG`; the data empty: `openOK_initPartial`
for a database, `fileInitC` for a partial one); kept, idle at its committed state (`open_alloc_idle`;
a partial file kept is `init`'s database, `fileInit_openOK`). -/
theorem open_commitC (N : Namespace) (lv : Nat) (E : CoPset) (hE : E ⊆ (⊤ : CoPset) \ ↑N) (X : IProp GF)
    (path : GoString) (i : Ino) (D : Data)
    (Q : BoltName → IProp GF) (hfs : FsNoErr) (P : IProp GF)
    (hP : P ⊢ fileHoldsMDurCI (GF := GF) i D) :
    ⧖ initC.txid ∗ AU <{ X ∗ P }> @ E, ∅
      <{ ∀∀ (γ : BoltName), ⌜γ.ns = N⌝ ∗ boltCrashRec γ i D D ∗ X, COMM Q γ }> ⊢
    |={⊤}=> ∃ (B : BNs) (c : CsN) (m : OsMeta) (xs : List ByteG),
      ⌜c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ xs.length = m.size ∧ m.size < 2 ^ 62 ∧ B.lvl = lv⌝ ∗
      bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
      Q ⟨mkGs B, N, B.lvl, path⟩ ∗ openStC D { path := path, ino := i, cs := some c } c B m xs := by
  iintro ⟨#Hrci, Hau⟩
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  ihave Hacc := fupd_open_maskE E _ $$ Hacc
  imod Hacc with Hacc
  imod (fupd_mask_subseteq (closeMask_sub_diff N E hE)) with Hrestore
  try isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨⟨HX, Hf⟩, Hucl⟩
  ihave Hf := hP $$ Hf
  icases Hucl with ⟨-, Hcommit⟩
  try isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  -- the commit, once the file is in its crash invariant
  ihave Htail : (∀ (B : BNs) (c : CsN) (m : OsMeta) (xs : List ByteG),
      ⌜c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ xs.length = m.size ∧ m.size < 2 ^ 62 ∧ B.lvl = lv⌝ -∗
      bCsInv (GF := GF) { path := path, ino := i, cs := some c } -∗ cnReg B (some c.cg) -∗
      boltCrashRec ⟨mkGs B, N, B.lvl, path⟩ i D D -∗
      openStC D { path := path, ino := i, cs := some c } c B m xs -∗
      |={closeMask N, ⊤}=> ∃ (B : BNs) (c : CsN) (m : OsMeta) (xs : List ByteG),
        ⌜c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ xs.length = m.size ∧ m.size < 2 ^ 62 ∧ B.lvl = lv⌝ ∗
        bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
        Q ⟨mkGs B, N, B.lvl, path⟩ ∗ openStC D { path := path, ino := i, cs := some c } c B m xs) $$ [Hcommit Hrestore HX]
  · iintro %B %c %m %xs %hf #Hci #Hreg Hrec Hst
    ihave Hc := Hcommit $$ %(⟨mkGs B, N, B.lvl, path⟩ : BoltName) [Hrec HX]
    · isplitr
      · ipureintro; rfl
      · iframe Hrec HX
    imod Hrestore
    imod (fupd_close_maskE E _) $$ Hc with HQ
    imodintro
    iexists B, c, m, xs
    iframe Hci Hreg HQ Hst
    ipureintro; exact hf
  unfold fileHoldsMDurCI
  icases Hf with (Hf | ⟨%hD, Hf⟩)
  · -- a settled durable database
    unfold fileHoldsMDurC boltImageRcpt
    icases Hf with ⟨%m, %bs, Hm, Hb, %hm, #Hrc⟩
    obtain ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩ := hm
    unfold boltImage at himg
    obtain ⟨⟨hlt, hal⟩, hfok⟩ := himg
    obtain ⟨C, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩ :
        ∃ C, fileImage bs C ∧ C.metaOk ∧ treeOK C ∧ flFileOK bs C ∧ C.hwm * 4096 ≤ bs.length ∧
          1 ≤ C.txid ∧ C.txid < 2 ^ 63 ∧ treeData C = D := by
      rcases hfok with ⟨h0, -⟩ | h
      · omega
      · exact h
    have hxf : (bs.map durB).map Prod.fst = bs := by simp [List.map_map, Function.comp_def]
    have hxl : (bs.map durB).length = m.size := by rw [List.length_map, hsz]
    have hroot := treeOK_root' C hC3
    have h8 : 8192 ≤ m.size := by rw [hsz]; omega
    have hok : openOK C D m (bs.map durB) :=
      ⟨by rw [hxf]; exact hC1, hC2, hC3, by rw [hxf]; exact hC4, by rw [hsz]; exact hC5, hC6, hC7, hC8⟩
    have hxsm : ∃ l, m.xs = some l ∧ ∀ x ∈ l, x = m.size := by
      obtain ⟨l, hl, hall⟩ := hxs
      exact ⟨l, hl, fun x hx => (hall x hx).trans hsz.symm⟩
    have hmx : m.size ≤ 0xFFFFFFFFFFFF := by unfold boltMaxMapSize at hlen; rw [hsz]; exact hlen
    by_cases hr : initRedo bs
    · -- `needsInit` re-initializes it: the empty data, `init`'s four pages
      have hp : initPartial bs := by
        rcases hr with h0 | ⟨hp, -⟩
        · omega
        · exact hp
      have hD0 : D = ∅ := openOK_initPartial C D m (bs.map durB) hok hxl (by rw [hxf]; exact hp)
      obtain ⟨h16, hpg⟩ := openOK_initPartial_pages C D m (bs.map durB) hok hxl (by rw [hxf]; exact hp)
      rw [hxf] at hpg
      have hci : bCsOk initA ⟨m, bs.map durB, 0, 0, .idle⟩ :=
        bCsOk_initA_dur m bs hsz (by rw [hlo]) (by rw [hhi]) hp.1
          (fun k x hk => by
            rcases hp.2 k x hk with h | h
            · exact .inl h
            · right; unfold initByte; rw [List.getD_eq_getElem?_getD, h]; rfl)
          (fun k hk1 hk2 => absurd hk2 (by omega))
          (.inr ⟨by omega, hpg⟩)
      imod open_alloc_initG N lv path i m (bs.map durB) (closeMask N) hfs hxl hcut hci $$ Hrci Hm Hb
        with ⟨%B, %c, %hc, #Hci, #Hreg, Hfi, Hnames, Hcst, Hrec⟩
      subst hD0
      have hf : c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ (bs.map durB).length = m.size ∧
          m.size < 2 ^ 62 ∧ B.lvl = lv := ⟨hc.1, hc.2.1, hmaps, hxl, by omega, hc.2.2⟩
      iapply Htail $$ %B %c %m %(bs.map durB) %hf Hci Hreg Hrec
      unfold openStC
      iright
      iframe Hfi Hnames Hcst
      ipureintro; exact ⟨rfl, by rw [hxf]; exact hr, by omega⟩
    · -- kept: idle at its committed state
      ihave #HrcC := fileRcpt_get bs C hC1 hC2 $$ Hrc
      imod open_alloc_idle N lv path i D C m bs (closeMask N) hfs hok hsz h8 (by rw [hlo, hsz])
        (by rw [hhi, hsz]) hcut hxsm (by rw [hsz]; exact hal) $$ HrcC Hm Hb
        with ⟨%B, %c, %hc, #Hci, #Hreg, Hm, Hb, Hnames, Hcst, Hrec⟩
      have hf : c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ (bs.map durB).length = m.size ∧
          m.size < 2 ^ 62 ∧ B.lvl = lv := ⟨hc.1, hc.2.1, hmaps, hxl, by rw [hsz]; exact hlt, hc.2.2⟩
      iapply Htail $$ %B %c %m %(bs.map durB) %hf Hci Hreg Hrec
      unfold openStC
      ileft
      iexists C
      iframe Hm Hb HrcC Hnames Hcst
      ipureintro
      exact ⟨hok, h8, by rw [hsz]; exact hlt, by rw [hsz]; exact hal, hmx, by rw [hlo, hsz],
        by rw [hhi, hsz], by rw [hxf]; exact hr⟩
  · -- a partly initialized durable file of the empty data
    subst hD
    unfold fileInitC
    icases Hf with ⟨%m, %bs, Hm, Hb, %hm⟩
    obtain ⟨hmaps, hsz, hlo, hhi, hle, hcut, hxs, hb, hpc, hord⟩ := hm
    have hxf : (bs.map durB).map Prod.fst = bs := by simp [List.map_map, Function.comp_def]
    have hxl : (bs.map durB).length = m.size := by rw [List.length_map, hsz]
    by_cases hr : initRedo bs
    · -- re-initialized
      have hci : bCsOk initA ⟨m, bs.map durB, 0, 0, .idle⟩ :=
        bCsOk_initA_dur m bs hsz hlo hhi hle hb hpc hord
      imod open_alloc_initG N lv path i m (bs.map durB) (closeMask N) hfs hxl hcut hci $$ Hrci Hm Hb
        with ⟨%B, %c, %hc, #Hci, #Hreg, Hfi, Hnames, Hcst, Hrec⟩
      have hf : c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ (bs.map durB).length = m.size ∧
          m.size < 2 ^ 62 ∧ B.lvl = lv := ⟨hc.1, hc.2.1, hmaps, hxl, by omega, hc.2.2⟩
      iapply Htail $$ %B %c %m %(bs.map durB) %hf Hci Hreg Hrec
      unfold openStC
      iright
      iframe Hfi Hnames Hcst
      ipureintro; exact ⟨rfl, by rw [hxf]; exact hr, by omega⟩
    · -- kept: `init`'s database
      obtain ⟨h16, C, hok, htx⟩ := fileInit_openOK m bs hsz hle hb hord hr
      ihave #HrcC : ⧖ C.txid $$ []
      · rw [htx]; iexact Hrci
      have hxsm : ∃ l, m.xs = some l ∧ ∀ x ∈ l, x = m.size := by
        obtain ⟨l, hl, hall⟩ := hxs
        exact ⟨l, hl, fun x hx => (hall x hx).trans hsz.symm⟩
      imod open_alloc_idle N lv path i ∅ C m bs (closeMask N) hfs hok hsz (by omega) (by rw [hlo, hsz])
        (by rw [hhi, hsz]) hcut hxsm (by rw [hsz, h16]) $$ HrcC Hm Hb
        with ⟨%B, %c, %hc, #Hci, #Hreg, Hm, Hb, Hnames, Hcst, Hrec⟩
      have hf : c.gc = B.bq ∧ c.N = crashN N ∧ m.maps = ∅ ∧ (bs.map durB).length = m.size ∧
          m.size < 2 ^ 62 ∧ B.lvl = lv := ⟨hc.1, hc.2.1, hmaps, hxl, by omega, hc.2.2⟩
      iapply Htail $$ %B %c %m %(bs.map durB) %hf Hci Hreg Hrec
      unfold openStC
      ileft
      iexists C
      iframe Hm Hb HrcC Hnames Hcst
      ipureintro
      exact ⟨hok, by omega, by omega, by rw [hsz, h16], by omega, by rw [hlo, hsz],
        by rw [hhi, hsz], by rw [hxf]; exact hr⟩

/-- `Open.spec`'s update reaches `os.OpenFile`'s mask (`osAuMask`): it leaves out OsFs's namespaces. -/
theorem boltAuMaskC_sub_au (N : Namespace) : boltAuMaskC N ⊆ osAuMask := by
  intro x hx
  obtain ⟨hx1, hsh⟩ := CoPset.in_diff.1 hx
  obtain ⟨-, hos⟩ := CoPset.in_diff.1 hx1
  unfold osAuMask
  exact CoPset.in_diff.2 ⟨CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, hos⟩, hsh⟩

/-- **The caller's update over an absent name, as `os.OpenFile.specCreateSnc`'s** (see the file
header; `Open.spec`'s update at the holder `inv (some q) r Q`, the name absent, so `openFileC` is
`⌜D = ∅⌝`): the share `r` of the claim on `b` goes to `os.OpenFile`'s step; at the create, the caller's
update commits with the new file's crash record (`open_alloc_init`, from the new file's `OsMeta`), the
claim as `crOut` leaves it; at an outcome without a create, it aborts and is dropped. (B4-R (C1′), folded
2026-12-06) Both updates are `osAUnc`s: each opening of `os.OpenFile`'s passes its token to the caller's
(`osAUnc_coiter`), at the caller's mask `boltAuMaskC N` inside `osAuMask`. -/
theorem open_au_create (N : Namespace) (lv : Nat) (path : GoString) (j : Ino) (Nb : NameSet) (b : GoString) (h : NamesH)
    (r : Qp) (D : Data) (Q : BoltName → Ino → IProp GF) (hfs : FsNoErr) (hn : h.cur !! b = none) :
    ⧖ initC.txid ∗
      osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ openFileC h b D)
        (fun x : BoltName × Option (Nat × Nat × Ino) × Ino => iprop(⌜x.1.ns = N ∧ crIno b h x.2.1 x.2.2⌝ ∗
          boltCrashRec x.1 x.2.2 D D ∗ crOut j Nb b h (DFrac.own r) x.2.1))
        (fun x => Q x.1 x.2.2) (boltAuMaskC N) ⊢
    osAUnc (osNames j Nb (DFrac.own r) h)
      (fun o => iprop(crOut j Nb b h (DFrac.own r) o ∗ crMeta o)) (openCreated N lv path D Q) := by
  have hf : openFileC (GF := GF) h b D = iprop(⌜D = ∅⌝) := by unfold openFileC; rw [hn]
  rw [hf]
  iintro ⟨#Hrc, Hau⟩
  iapply osAUnc_coiter _ _ _ iprop(osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ ⌜D = ∅⌝)
      (fun x : BoltName × Option (Nat × Nat × Ino) × Ino => iprop(⌜x.1.ns = N ∧ crIno b h x.2.1 x.2.2⌝ ∗
        boltCrashRec x.1 x.2.2 D D ∗ crOut j Nb b h (DFrac.own r) x.2.1))
      (fun x => Q x.1 x.2.2) (boltAuMaskC N)) $$ [] Hau
  iintro !> Hau
  unfold osAUncPre
  iintro Hnc
  ihave Hacc := osAUnc_unfold _ _ _ (boltAuMaskC N) $$ Hau
  unfold osAUncPre
  imod (fupd_mask_subseteq (boltAuMaskC_sub_au N)) with Hclose
  imod Hacc $$ Hnc with ⟨⟨Hn, %hD⟩, Hnc, Hcl⟩
  imodintro
  iframe Hn Hnc
  isplit
  · iintro Hn
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ [Hn] with Hau
    · iframe Hn; ipureintro; exact hD
    imod Hclose
    imodintro
    iexact Hau
  · iintro %o Hβ
    cases o with
    | none =>
      dsimp only [crOut, crMeta, openCreated]
      icases Hβ with ⟨Hn, -⟩
      icases Hcl with ⟨Hab, -⟩
      imod Hab $$ [Hn] with -
      · iframe Hn; ipureintro; exact hD
      imod Hclose
      imodintro; itrivial
    | some xsi =>
      obtain ⟨x, s, i⟩ := xsi
      dsimp only [crMeta, openCreated]
      icases Hβ with ⟨Ho, Hm⟩
      imod open_alloc_init N lv path i ∅ hfs $$ Hrc Hm with ⟨%B, %c, %Hc, #Hci, #Hreg, Hfi, Hnames, Hst, Hrec⟩
      icases Hcl with ⟨-, Hco⟩
      subst hD
      imod Hco $$ %(((⟨mkGs B, N, B.lvl, path⟩ : BoltName), some (x, s, i), i) : BoltName × Option (Nat × Nat × Ino) × Ino)
          [Ho Hrec] with HQ
      · iframe Ho Hrec
        ipureintro; exact ⟨rfl, rfl⟩
      imod Hclose
      imodintro
      unfold openCreatedI
      iexists B, c
      iframe Hci Hreg Hfi Hnames Hst HQ
      ipureintro; exact ⟨Hc.1, Hc.2.1, rfl, Hc.2.2⟩

end au

end bbolt
end EtcdGrove
end Perennial
