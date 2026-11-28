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
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Boot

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


/-- The next generation's local ghost state at the statement's Go context (`rsrvPc`'s). -/
abbrev atCtx (L : GooseLocalGS GF) : GooseLocalGS GF := { L with goose_go_local_context := lctx }

/-- **Every generation of server `j`, from its boot's pieces** (see the file header): the command's first-run boot
`Hboot`, its `main` from the generation's resources `Hmain` (RMains over `ServerR`), the crash wand `Hcrash` (`rg_crash`). -/
theorem rsrvPc_crashBoot_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) (j : Nat) (init : val) (main pkg : GoString) (getIs : GoString → IProp GF)
    [hpi : IsPkgInit (IProp GF) pkg]
    (Hboot : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      {{ ownGoState (hG := Lgs) ∅ }} (App (Val init) (Val #()))
        {{ RET #(); ownInitializing getIs ∗ isPkgInit (PROP := IProp GF) pkg ∗ net.rpc.codecUnset }})
    (Hmain : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF) (rg : RG),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31 →
      {{ isPkgInit (PROP := IProp GF) pkg ∗ (srvShareP K j ∗ threadTok ∗ rgInv K j rg ∗ rgMain rg) ∗
          net.rpc.codecUnset }} (App (Val (@! main)) (Val #())) {{ RET #(); True }})
    (Hcrash : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF) (rg : RG) (L' : GooseLocalGS GF)
        (V' : Fs.Hist),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      rgKeep K j rg ∗ srvShareP K j ∗ £ 1 ∗ crashed (hC := Lcr) ∗
        Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩))
          (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗ Fs.osInv (L := atCtx L') ⊢
        |={⊤}=> rsrvGen (hG := ⟨G, atCtx L'⟩) K j) :
    CrashBootWpT hraftThreadBound (bootFs init main) (rsrvPc K j) := by
  intro L hL hT
  obtain ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩ := L
  dsimp only at hL
  subst hL
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  haveI htb : ThreadBoundLe GF (2 ^ 28) := ⟨hT⟩
  have hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31 := by
    have := hRB.receiptBound_le
    have h2 : threadBound GF ≤ 2 ^ 28 := hT
    constructor <;> omega
  unfold rsrvPc
  iintro ⟨Hgs, Hgen⟩ Htok
  imod rg_boot K j $$ Hgen with ⟨%rg, #Hsh, #Hinv, Hmain, Hkeep⟩
  imodintro
  isplitl [Hgs Hmain Htok]
  · iapply (wp_bootFs init main pkg getIs net.rpc.codecUnset (Hboot Lexts Lheap Lgs Lthr Lcr)
      iprop(srvShareP K j ∗ threadTok ∗ rgInv K j rg ∗ rgMain rg) (Hmain Lexts Lheap Lgs Lthr Lcr rg htb hb))
      $$ [Htok Hmain] Hgs
    iframe Hsh Hinv Hmain Htok
  · iintro %L' %V' #Hcr Hos' Hrest Hgs' Hlc
    imod Hcrash Lexts Lheap Lgs Lthr Lcr rg L' V' $$ [Hkeep Hsh Hlc Hcr Hrest Hos'] with Hg'
    · iframe Hkeep Hsh Hlc Hcr; iframe
      iapply (show Fs.osInv (L := L') ⊢ Fs.osInv (L := atCtx L') from by with_unfolding_all exact .rfl)
      iexact Hos'
    imodintro
    iframe Hgs' Hg'

end first

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
