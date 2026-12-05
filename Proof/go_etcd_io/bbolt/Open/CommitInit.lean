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

end bbolt
end EtcdGrove
end Perennial
