/-
(hraft_robust R6) **The restartable servers' obligations in the crash bridge** (`Net/Statement/NetFsBridgeT.lean`):
`rsrvPc_first` (the first generation's `rsrvPc`, from the start's share and the file extension's start resources of a
file system in which the data directory is an empty root) and `rsrvPc_crashBoot` (every generation: the boot of
`rsrvPc` (`rg_boot`), the command's boot program from its first-run boot and its `main` (`wp_bootFs`, `RMains`), and
the crash wand (`rg_crash`)). A linking module (it applies the kit's linked `ServerR`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.StableBoot
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.First

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net NetFs

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft.examples.hraftnet

attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet
  kvraftExts_hasFs GooseGlobalGS.gooseInvGS

section first
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

/-- **Server `j`'s first generation** (see the file header). -/
theorem rsrvPc_first [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] (K : HK GF) (j : Nat)
    (hj : 1 ≤ j ∧ j ≤ 6) (st : Fs.OsState) (hst : Fs.FsInit st)
    (hroot : hraftDataDir ∈ st.fs.roots.map (·.1))
    (hempty : ∀ c, st.lookup (joinPath hraftDataDir [c]) = none) :
    srvShare (hG := atStartFs lctx G) K j ⊢ ∀ L : GooseLocalGS GF, ⌜L.goose_go_local_context = lctx⌝ -∗
      fsStartRes L st -∗ ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ rsrvPc K j L := by
  iintro Hsh %L %hL Hfs Hgs
  obtain ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩ := L
  dsimp only at hL
  subst hL
  ihave Hsh := srvShare_atFs G Lexts Lheap Lgs Lthr Lcr K j $$ Hsh
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  unfold fsStartRes
  icases Hfs with ⟨#Hos, -, Ht⟩
  imod rsrvGen_first K j st hst hroot hempty $$ Hsh Hos Ht with Hg
  imodintro
  unfold rsrvPc
  iframe Hgs Hg

end first

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
