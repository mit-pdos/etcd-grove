/-
(hraft_robust R6) The restartable server commands' `main`s (`examples/hraftnet/cmd/rserver1..6`): each
`rserver.ServerR(j, rserver.DataDir)`, from `ServerR`'s spec (as `Mains.lean`'s servers): the server's persistent
share, net/rpc's codec unregistered (its boot's, `RBootCmdsLinked.lean`), the main thread's token, the
generation's invariant and the main goroutine's resources (`rserver/BootDefs.lean`). The packages' facts
`ServerR` takes follow from the command's.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver1.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver2.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver3.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver4.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver5.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver6.Base
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR
public import Net.Proof.net.rpc.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.rserver

namespace github_com.hashicorp.raft.examples.hraftnet.cmd.rserver1

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : cmd.rserver1.Assumptions]
variable [π : NetProtoGS]

theorem wp_main (wp_ServerR : github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HK GF) (rg : RG)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver1 ∗ srvShareP K 1 ∗
        net.rpc.codecUnset ∗ threadTok ∗ rserver.rgInv K 1 rg ∗ rgMain rg }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hsh, Hcu, Htok, Hinv, Hmain⟩
  ihave #Hkp : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver) $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  (try wp_auto)
  wp_apply wp_ServerR htb K 1 rg (by omega) (by omega) $$ [Hsh Hcu Htok Hinv Hmain]
  · iframe #
    iframe Hsh Htok Hinv Hmain
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.cmd.rserver1

namespace github_com.hashicorp.raft.examples.hraftnet.cmd.rserver2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : cmd.rserver2.Assumptions]
variable [π : NetProtoGS]

theorem wp_main (wp_ServerR : github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HK GF) (rg : RG)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver2 ∗ srvShareP K 2 ∗
        net.rpc.codecUnset ∗ threadTok ∗ rserver.rgInv K 2 rg ∗ rgMain rg }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hsh, Hcu, Htok, Hinv, Hmain⟩
  ihave #Hkp : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver) $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  (try wp_auto)
  wp_apply wp_ServerR htb K 2 rg (by omega) (by omega) $$ [Hsh Hcu Htok Hinv Hmain]
  · iframe #
    iframe Hsh Htok Hinv Hmain
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.cmd.rserver2

namespace github_com.hashicorp.raft.examples.hraftnet.cmd.rserver3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : cmd.rserver3.Assumptions]
variable [π : NetProtoGS]

theorem wp_main (wp_ServerR : github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HK GF) (rg : RG)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver3 ∗ srvShareP K 3 ∗
        net.rpc.codecUnset ∗ threadTok ∗ rserver.rgInv K 3 rg ∗ rgMain rg }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hsh, Hcu, Htok, Hinv, Hmain⟩
  ihave #Hkp : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver) $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  (try wp_auto)
  wp_apply wp_ServerR htb K 3 rg (by omega) (by omega) $$ [Hsh Hcu Htok Hinv Hmain]
  · iframe #
    iframe Hsh Htok Hinv Hmain
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.cmd.rserver3

namespace github_com.hashicorp.raft.examples.hraftnet.cmd.rserver4

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : cmd.rserver4.Assumptions]
variable [π : NetProtoGS]

theorem wp_main (wp_ServerR : github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HK GF) (rg : RG)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver4 ∗ srvShareP K 4 ∗
        net.rpc.codecUnset ∗ threadTok ∗ rserver.rgInv K 4 rg ∗ rgMain rg }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hsh, Hcu, Htok, Hinv, Hmain⟩
  ihave #Hkp : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver) $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  (try wp_auto)
  wp_apply wp_ServerR htb K 4 rg (by omega) (by omega) $$ [Hsh Hcu Htok Hinv Hmain]
  · iframe #
    iframe Hsh Htok Hinv Hmain
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.cmd.rserver4

namespace github_com.hashicorp.raft.examples.hraftnet.cmd.rserver5

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : cmd.rserver5.Assumptions]
variable [π : NetProtoGS]

theorem wp_main (wp_ServerR : github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HK GF) (rg : RG)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver5 ∗ srvShareP K 5 ∗
        net.rpc.codecUnset ∗ threadTok ∗ rserver.rgInv K 5 rg ∗ rgMain rg }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hsh, Hcu, Htok, Hinv, Hmain⟩
  ihave #Hkp : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver) $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  (try wp_auto)
  wp_apply wp_ServerR htb K 5 rg (by omega) (by omega) $$ [Hsh Hcu Htok Hinv Hmain]
  · iframe #
    iframe Hsh Htok Hinv Hmain
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.cmd.rserver5

namespace github_com.hashicorp.raft.examples.hraftnet.cmd.rserver6

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : cmd.rserver6.Assumptions]
variable [π : NetProtoGS]

theorem wp_main (wp_ServerR : github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HK GF) (rg : RG)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.cmd.rserver6 ∗ srvShareP K 6 ∗
        net.rpc.codecUnset ∗ threadTok ∗ rserver.rgInv K 6 rg ∗ rgMain rg }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hsh, Hcu, Htok, Hinv, Hmain⟩
  ihave #Hkp : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver) $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  (try wp_auto)
  wp_apply wp_ServerR htb K 6 rg (by omega) (by omega) $$ [Hsh Hcu Htok Hinv Hmain]
  · iframe #
    iframe Hsh Htok Hinv Hmain
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.cmd.rserver6

end Perennial
