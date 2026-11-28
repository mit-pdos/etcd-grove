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
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Crash
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.RBootCmdsLinked
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.RMains
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net NetFs

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft.examples.hraftnet

attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet
  kvraftExts_hasFs kvraftExts_hasReflect GooseGlobalGS.gooseInvGS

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
`Hboot`, its `main` from the generation's resources `Hmain` (RMains over `ServerR`), the crash wand (`rg_crash`). -/
theorem rsrvPc_crashBoot_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) (j : Nat) (e : Expr)
    (Hwp : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF) (rg : RG),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31 →
      ⊢ srvShareP K j ∗ threadTok ∗ rgInv K j rg ∗ rgMain rg -∗ ownGoState ∅ -∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) :
    CrashBootWpT hraftThreadBound e (rsrvPc K j) := by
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
  · iapply (Hwp Lexts Lheap Lgs Lthr Lcr rg htb hb) $$ [Htok Hmain] Hgs
    iframe Hsh Hinv Hmain Htok
  · iintro %L' %V' #Hcr Hos' Hrest Hgs' Hlc
    imod rg_crash K j rg L' V' $$ [Hkeep Hsh Hlc Hcr Hrest Hos'] with Hg'
    · iframe Hkeep Hsh Hlc Hcr
      isplitl [Hrest]
      · iapply (show Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := L')) [] false V' ⊢
            Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) [] false V'
          from by with_unfolding_all exact .rfl)
        iexact Hrest
      iapply (show Fs.osInv (L := L') ⊢ Fs.osInv (L := nextL L') from by with_unfolding_all exact .rfl)
      iexact Hos'
    imodintro
    iframe Hgs' Hg'

end first

section crashBoot1
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver1.Assumptions]

set_option maxHeartbeats 4000000 in
/-- **Every generation of server 1** (`cmd/rserver1`), given `ServerR`'s spec at every heap of the statement's Go
context (the kit's Link). -/
theorem rsrvPc_crashBoot1_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF)
    (HS : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → ServerR.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver1.initialize' cmd.rserver1.main) (rsrvPc K 1) := by
  refine rsrvPc_crashBoot_of K 1 _ ?_
  intro Lexts Lheap Lgs Lthr Lcr rg htb hb
  letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro HP Hgs
  iapply (wp_bootFs cmd.rserver1.initialize' cmd.rserver1.main
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver1 _ net.rpc.codecUnset cmd.rserver1.wp_boot
    iprop(srvShareP K 1 ∗ threadTok ∗ rserver.rgInv K 1 rg ∗ rgMain rg) ?_) $$ HP Hgs
  iintro %Φ ⟨Hp, ⟨Hs, Ht, Hi, Hm⟩, Hc⟩ HΦ
  iapply (cmd.rserver1.wp_main (HS Lexts Lheap Lgs Lthr Lcr htb) K rg hb) $$ [Hp Hs Hc Ht Hi Hm] HΦ
  iframe

end crashBoot1

section crashBoot2
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver2.Assumptions]

set_option maxHeartbeats 4000000 in
/-- **Every generation of server 2** (`cmd/rserver2`), given `ServerR`'s spec at every heap of the statement's Go
context (the kit's Link). -/
theorem rsrvPc_crashBoot2_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF)
    (HS : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → ServerR.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver2.initialize' cmd.rserver2.main) (rsrvPc K 2) := by
  refine rsrvPc_crashBoot_of K 2 _ ?_
  intro Lexts Lheap Lgs Lthr Lcr rg htb hb
  letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro HP Hgs
  iapply (wp_bootFs cmd.rserver2.initialize' cmd.rserver2.main
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver2 _ net.rpc.codecUnset cmd.rserver2.wp_boot
    iprop(srvShareP K 2 ∗ threadTok ∗ rserver.rgInv K 2 rg ∗ rgMain rg) ?_) $$ HP Hgs
  iintro %Φ ⟨Hp, ⟨Hs, Ht, Hi, Hm⟩, Hc⟩ HΦ
  iapply (cmd.rserver2.wp_main (HS Lexts Lheap Lgs Lthr Lcr htb) K rg hb) $$ [Hp Hs Hc Ht Hi Hm] HΦ
  iframe

end crashBoot2

section crashBoot3
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver3.Assumptions]

set_option maxHeartbeats 4000000 in
/-- **Every generation of server 3** (`cmd/rserver3`), given `ServerR`'s spec at every heap of the statement's Go
context (the kit's Link). -/
theorem rsrvPc_crashBoot3_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF)
    (HS : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → ServerR.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver3.initialize' cmd.rserver3.main) (rsrvPc K 3) := by
  refine rsrvPc_crashBoot_of K 3 _ ?_
  intro Lexts Lheap Lgs Lthr Lcr rg htb hb
  letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro HP Hgs
  iapply (wp_bootFs cmd.rserver3.initialize' cmd.rserver3.main
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver3 _ net.rpc.codecUnset cmd.rserver3.wp_boot
    iprop(srvShareP K 3 ∗ threadTok ∗ rserver.rgInv K 3 rg ∗ rgMain rg) ?_) $$ HP Hgs
  iintro %Φ ⟨Hp, ⟨Hs, Ht, Hi, Hm⟩, Hc⟩ HΦ
  iapply (cmd.rserver3.wp_main (HS Lexts Lheap Lgs Lthr Lcr htb) K rg hb) $$ [Hp Hs Hc Ht Hi Hm] HΦ
  iframe

end crashBoot3

section crashBoot4
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver4.Assumptions]

set_option maxHeartbeats 4000000 in
/-- **Every generation of server 4** (`cmd/rserver4`), given `ServerR`'s spec at every heap of the statement's Go
context (the kit's Link). -/
theorem rsrvPc_crashBoot4_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF)
    (HS : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → ServerR.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver4.initialize' cmd.rserver4.main) (rsrvPc K 4) := by
  refine rsrvPc_crashBoot_of K 4 _ ?_
  intro Lexts Lheap Lgs Lthr Lcr rg htb hb
  letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro HP Hgs
  iapply (wp_bootFs cmd.rserver4.initialize' cmd.rserver4.main
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver4 _ net.rpc.codecUnset cmd.rserver4.wp_boot
    iprop(srvShareP K 4 ∗ threadTok ∗ rserver.rgInv K 4 rg ∗ rgMain rg) ?_) $$ HP Hgs
  iintro %Φ ⟨Hp, ⟨Hs, Ht, Hi, Hm⟩, Hc⟩ HΦ
  iapply (cmd.rserver4.wp_main (HS Lexts Lheap Lgs Lthr Lcr htb) K rg hb) $$ [Hp Hs Hc Ht Hi Hm] HΦ
  iframe

end crashBoot4

section crashBoot5
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver5.Assumptions]

set_option maxHeartbeats 4000000 in
/-- **Every generation of server 5** (`cmd/rserver5`), given `ServerR`'s spec at every heap of the statement's Go
context (the kit's Link). -/
theorem rsrvPc_crashBoot5_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF)
    (HS : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → ServerR.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver5.initialize' cmd.rserver5.main) (rsrvPc K 5) := by
  refine rsrvPc_crashBoot_of K 5 _ ?_
  intro Lexts Lheap Lgs Lthr Lcr rg htb hb
  letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro HP Hgs
  iapply (wp_bootFs cmd.rserver5.initialize' cmd.rserver5.main
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver5 _ net.rpc.codecUnset cmd.rserver5.wp_boot
    iprop(srvShareP K 5 ∗ threadTok ∗ rserver.rgInv K 5 rg ∗ rgMain rg) ?_) $$ HP Hgs
  iintro %Φ ⟨Hp, ⟨Hs, Ht, Hi, Hm⟩, Hc⟩ HΦ
  iapply (cmd.rserver5.wp_main (HS Lexts Lheap Lgs Lthr Lcr htb) K rg hb) $$ [Hp Hs Hc Ht Hi Hm] HΦ
  iframe

end crashBoot5

section crashBoot6
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver6.Assumptions]

set_option maxHeartbeats 4000000 in
/-- **Every generation of server 6** (`cmd/rserver6`), given `ServerR`'s spec at every heap of the statement's Go
context (the kit's Link). -/
theorem rsrvPc_crashBoot6_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF)
    (HS : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → ServerR.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver6.initialize' cmd.rserver6.main) (rsrvPc K 6) := by
  refine rsrvPc_crashBoot_of K 6 _ ?_
  intro Lexts Lheap Lgs Lthr Lcr rg htb hb
  letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro HP Hgs
  iapply (wp_bootFs cmd.rserver6.initialize' cmd.rserver6.main
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver6 _ net.rpc.codecUnset cmd.rserver6.wp_boot
    iprop(srvShareP K 6 ∗ threadTok ∗ rserver.rgInv K 6 rg ∗ rgMain rg) ?_) $$ HP Hgs
  iintro %Φ ⟨Hp, ⟨Hs, Ht, Hi, Hm⟩, Hc⟩ HΦ
  iapply (cmd.rserver6.wp_main (HS Lexts Lheap Lgs Lthr Lcr htb) K rg hb) $$ [Hp Hs Hc Ht Hi Hm] HΦ
  iframe

end crashBoot6

section final1
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver1.Assumptions] [bvi : go.BasicIntoValInj]

/-- **Every generation of server 1** (`cmd/rserver1`; `CrashBootWpT`, over the kit's linked `ServerR`). -/
theorem rsrvPc_crashBoot1 [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver1.initialize' cmd.rserver1.main) (rsrvPc K 1) :=
  rsrvPc_crashBoot1_of K (fun Lexts Lheap Lgs Lthr Lcr htb =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.rserver.wp_ServerR)

end final1

section final2
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver2.Assumptions] [bvi : go.BasicIntoValInj]

/-- **Every generation of server 2** (`cmd/rserver2`; `CrashBootWpT`, over the kit's linked `ServerR`). -/
theorem rsrvPc_crashBoot2 [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver2.initialize' cmd.rserver2.main) (rsrvPc K 2) :=
  rsrvPc_crashBoot2_of K (fun Lexts Lheap Lgs Lthr Lcr htb =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.rserver.wp_ServerR)

end final2

section final3
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver3.Assumptions] [bvi : go.BasicIntoValInj]

/-- **Every generation of server 3** (`cmd/rserver3`; `CrashBootWpT`, over the kit's linked `ServerR`). -/
theorem rsrvPc_crashBoot3 [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver3.initialize' cmd.rserver3.main) (rsrvPc K 3) :=
  rsrvPc_crashBoot3_of K (fun Lexts Lheap Lgs Lthr Lcr htb =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.rserver.wp_ServerR)

end final3

section final4
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver4.Assumptions] [bvi : go.BasicIntoValInj]

/-- **Every generation of server 4** (`cmd/rserver4`; `CrashBootWpT`, over the kit's linked `ServerR`). -/
theorem rsrvPc_crashBoot4 [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver4.initialize' cmd.rserver4.main) (rsrvPc K 4) :=
  rsrvPc_crashBoot4_of K (fun Lexts Lheap Lgs Lthr Lcr htb =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.rserver.wp_ServerR)

end final4

section final5
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver5.Assumptions] [bvi : go.BasicIntoValInj]

/-- **Every generation of server 5** (`cmd/rserver5`; `CrashBootWpT`, over the kit's linked `ServerR`). -/
theorem rsrvPc_crashBoot5 [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver5.initialize' cmd.rserver5.main) (rsrvPc K 5) :=
  rsrvPc_crashBoot5_of K (fun Lexts Lheap Lgs Lthr Lcr htb =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.rserver.wp_ServerR)

end final5

section final6
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [cmd_sem : cmd.rserver6.Assumptions] [bvi : go.BasicIntoValInj]

/-- **Every generation of server 6** (`cmd/rserver6`; `CrashBootWpT`, over the kit's linked `ServerR`). -/
theorem rsrvPc_crashBoot6 [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) :
    CrashBootWpT hraftThreadBound (bootFs cmd.rserver6.initialize' cmd.rserver6.main) (rsrvPc K 6) :=
  rsrvPc_crashBoot6_of K (fun Lexts Lheap Lgs Lthr Lcr htb =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.rserver.wp_ServerR)

end final6

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
