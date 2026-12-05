/-
**The crash-mode `Open`'s commit point for a file it creates** (B7, step D; `Open.specC`'s absent
name; Lean-first, no Rocq counterpart). When the name `Open` opens is absent, `os.OpenFile` creates the
file, and a crash right after the create may leave the name naming the new empty file durably: so the
caller's atomic update commits at the create step (inside `os.OpenFile.specCreateS`'s update, where the
new file's `OsMeta` is handed over, `crMeta`). `open_alloc_init` is the ghost part of that commit: the
new, empty file into its crash invariant at phase `init` (`bfile_alloc_init`, value `initA`), the
database's names allocated at `init`'s committed state `initC` (`openNames`), and the crash record of the
empty data, `boltCrashRec ⟨mkGs B, N⟩ i ∅ ∅` (at version `initC.txid`, its evidence the synced mark),
with the client's half of the committed data; `Open` keeps the writer's share while `init` runs
(`bFileI`), which `DB.init.specC` takes.
-/
module

public import Proof.go_etcd_io.bbolt.Open.Commit
public import Proof.go_etcd_io.bbolt.Inv.BFileInit
public import Proof.os.OpenFileTruncLemmas
public import Spec.os.OpenFileS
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
  refine ⟨?_, ?_, Nat.zero_le _⟩
  · intro b _
    refine ⟨[((0 : w8), 0)], ?_, ?_⟩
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
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact .inl rfl
  · intro b x hx
    simp at hx

end pure

section commit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The created file into its crash invariant, the database named, the record of the empty data**
(see the file header). -/
theorem open_alloc_init (N : Namespace) (path : GoString) (i : Ino) (E : CoPset) (hfs : FsNoErr) :
    ⊢ ⧖ initC.txid -∗ osMeta (GF := GF) i (DFrac.own 1) newMeta ={E}=∗
      ∃ (B : BNs) (c : CsN), ⌜c.gc = B.bq ∧ c.N = crashN N⌝ ∗
        bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
        bFileI { path := path, ino := i, cs := some c } c newMeta [] ∗
        openNames B initC ∗ boltStateDef B (1 : Qp).half (treeData initC) ∗
        boltCrashRec ⟨mkGs B, N⟩ i ∅ ∅ := by
  iintro #Hrc Hm
  imod ghostVar_alloc (GF := GF) () with ⟨%γbq, Hbq⟩
  ihave Hb : osBytes (GF := GF) i 0 (DFrac.own 1) [] $$ []
  · iapply osBytes_nil
  imod bfile_alloc_init path i γbq (crashN N) newMeta [] E rfl rfl bCsOk_initA_new hfs $$ Hm Hb Hrc
    with ⟨%c, %hc, #Hci, Hfi, Hcv, #Hh, #Hsy⟩
  imod dghostVar_alloc (GF := GF) (some c.cg) with ⟨%gcn, Hreg⟩
  imod dghostVar_persist gcn 1 (some c.cg) $$ Hreg with #Hreg
  imod openNames_alloc (GF := GF) γbq gcn initC E with ⟨%B, %HB, Hnames, Hst⟩
  obtain ⟨hBbq, hBcn⟩ := HB
  rw [← hBbq, ← hBcn]
  have hcgc : c.gc = B.bq := hc.1.trans hBbq.symm
  icases (ghostVar_split_half B.st _ _).1 $$ Hst with ⟨Hst1, Hst2⟩
  icases (ghostVar_split_half B.bq 1 ()).1 $$ Hbq with ⟨Hbq1, Hbq2⟩
  icases (ghostVar_split_half c.cg.cv _ _).1 $$ Hcv with ⟨Hcv1, Hcv2⟩
  ihave #Hinv := (show bCsInv (GF := GF) { path := path, ino := i, cs := some c } ⊢
      csInvIR c.N i c.g c.ga c.gc bCsOk (bR c.cg) from by unfold bCsInv; exact .rfl) $$ Hci
  ihave Hrec : boltCrashRec (GF := GF) ⟨mkGs B, N⟩ i ∅ ∅ $$ [Hst1 Hbq1 Hcv1]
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
  · ipureintro; exact ⟨hcgc, hc.2⟩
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

end commit

section au
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [os.Assumptions]

/-- **What `Open` holds after `os.OpenFile`'s update over an absent name committed** (the outcome
`o`): nothing after an outcome without a create (an error: the caller's update dropped); after the
create of the inode `i`, the created file in its crash invariant at phase `init` (`bFileI`), the
database's names at `initC`, the client's half of the empty data and the caller's `Q γ i`. -/
def openCreated (N : Namespace) (path : GoString) (D : Data) (Q : BoltName → Ino → IProp GF) :
    Option (Nat × Nat × Ino) → IProp GF
  | none => iprop(True)
  | some (_, _, i) => iprop(∃ (B : BNs) (c : CsN), ⌜c.gc = B.bq ∧ c.N = crashN N ∧ D = ∅⌝ ∗
      bCsInv (GF := GF) { path := path, ino := i, cs := some c } ∗ cnReg B (some c.cg) ∗
      bFileI { path := path, ino := i, cs := some c } c newMeta [] ∗
      openNames B initC ∗ boltStateDef B (1 : Qp).half (treeData initC) ∗ Q ⟨mkGs B, N⟩ i)

theorem osAuMask_diff_sub (N : Namespace) : osAuMask \ (↑N : CoPset) ⊆ osAuMask :=
  fun x hx => (CoPset.in_diff.1 hx).1

/-- **The caller's update over an absent name, as `os.OpenFile.specCreateS`'s** (see the file
header): the share `r` of the claim on `b` goes to `os.OpenFile`'s step; at the create, the caller's
update commits with the new file's crash record (`open_alloc_init`, from the new file's `OsMeta`), the
claim as `crOut` leaves it; at an outcome without a create, it aborts and is dropped. -/
theorem open_au_create (N : Namespace) (path : GoString) (j : Ino) (b : GoString) (h : NamesH)
    (r : Qp) (D : Data) (Q : BoltName → Ino → IProp GF) (hfs : FsNoErr) :
    ⧖ initC.txid ∗
      AU <{ osNames j (.only [b]) (DFrac.own r) h ∗ ⌜D = ∅⌝ }> @ osAuMask \ ↑N, ∅
        <{ ∀∀ (γ : BoltName) (oc : Option (Nat × Nat × Ino)) (i : Ino), ⌜γ.ns = N ∧ crIno b h oc i⌝ ∗
             crOut j b h (DFrac.own r) oc ∗ boltCrashRec γ i D D, COMM Q γ i }> ⊢
    osAU (osNames j (.only [b]) (DFrac.own r) h)
      (fun o => iprop(crOut j b h (DFrac.own r) o ∗ crMeta o)) (openCreated N path D Q) := by
  refine (BI.sep_mono_right (atomic_update_mask_weaken (osAuMask_diff_sub N))).trans ?_
  unfold osAU
  refine tac_aupd_intro .rfl (by iintro #H; imodintro; iexact H) ?_
  iintro ⟨#Hrc, Hau⟩
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  try isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨⟨Hn, %hD⟩, Hcl⟩
  imodintro
  try isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iframe Hn
  isplit
  · iintro Hn
    icases Hcl with ⟨Hab, -⟩
    iapply Hab
    iframe Hn
    ipureintro; exact hD
  · iintro %o Hβ
    cases o with
    | none =>
      dsimp only [crOut, crMeta, openCreated]
      icases Hβ with ⟨Hn, -⟩
      icases Hcl with ⟨Hab, -⟩
      imod Hab $$ [Hn] with -
      · iframe Hn; ipureintro; exact hD
      imodintro; itrivial
    | some xsi =>
      obtain ⟨x, s, i⟩ := xsi
      dsimp only [crMeta, openCreated]
      icases Hβ with ⟨Ho, Hm⟩
      imod open_alloc_init N path i ∅ hfs $$ Hrc Hm with ⟨%B, %c, %Hc, #Hci, #Hreg, Hfi, Hnames, Hst, Hrec⟩
      icases Hcl with ⟨-, Hco⟩
      try isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hco
      subst hD
      imod Hco $$ %(⟨mkGs B, N⟩ : BoltName) %(some (x, s, i)) %i [Ho Hrec] with HQ
      · iframe Ho Hrec
        ipureintro; exact ⟨rfl, rfl⟩
      imodintro
      iexists B, c
      iframe Hci Hreg Hfi Hnames Hst HQ
      ipureintro; exact ⟨Hc.1, Hc.2, rfl⟩

end au

end bbolt
end EtcdGrove
end Perennial
