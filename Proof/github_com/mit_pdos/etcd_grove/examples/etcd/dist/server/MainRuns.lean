/-
**`mainRuns` from `etcdmain.Main.spec`**: what `Main.spec` asks of the command line holds of `Args(c)` (`mainArgs_startPremises`), and what it asks of the
environment is `etcdEnvClean`, which `EtcdMain` has checked. The rest of its precondition is `mainRunRows`: the program's start, the data directory and
the frame `F`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.Main
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainEnv
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.StartArgs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open etcdmain Fs
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [main_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **What etcd's `main` needs beyond what the wrapper gives it**: `etcdmain` initialized, the default log level, the machine's directories with the
member's data directory, the lower bound on package state (no package that fixes `grpc.EnableTracing` is initialized), and `F`. -/
def mainRunRows (F : IProp GF) (lvl : GoString) (R : Roots) (qc : Qp) (D : etcdmain.DataDir) (dir : GoString)
    (g : GoString → IProp GF) (σ0 : GMap GoString Bool) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗
    globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
    osInv ∗ osSharedInv R ∗ D.own R dir qc ∗ ownInitLb (pkgInitOff grpcFixers g) σ0 ∗ F)

/-- The frame of `Main.spec` is `mainEnvOk ∗ F`: its proof reads the environment too (grpc's proxy variables). -/
theorem mainRuns_of_Main {c : server.Config} (ps : List server.Peer) (h : cfgArgsOk c) (F : IProp GF) (lvl : GoString) (R : Roots)
    (qc : Qp) (D : etcdmain.DataDir) (hD : D.hasProxy = false) (g : GoString → IProp GF) (σ0 : GMap GoString Bool)
    (hMain : etcdmain.Main.spec (GF := GF) (hG := hG) embed.defaultLogging iprop(mainEnvOk (hG := hG) ∗ F) lvl (mainArgs c ps) R qc D) :
    mainRuns (hG := hG) (mainRunRows (hG := hG) F lvl R qc D (go!"/tmp/etcd-grove-data/" ++ c.Name' ++ go!".etcd") g σ0) c ps := by
  obtain ⟨hok, hst, hlog⟩ := mainArgs_startPremises (hG := hG) ps h lvl
  intro argsSl
  iintro %Φ ⟨Hok, #Hargs, Hrows⟩ HΦ
  iunfold mainEnvOk at Hok
  icases Hok with ⟨Hproxy, Henv⟩
  iunfold etcdEnvClean at Henv
  icases Henv with %henv
  have hclean : ∀ n : GoString, go!"ETCD_" <+: n → Fs.fsEnv (L := hG.goose_localGS) n = [] := henv.get
  iunfold mainRunRows at Hrows
  icases Hrows with ⟨#Hpkg, #Hlvl, #Hos, #Hosh, HD, Hlb, HF⟩
  iapply hMain argsSl go!"etcd" _ g σ0 hok hst (hclean _ (by decide))
    (fun n _ _ => hclean _ ⟨n.map flags.envByte, by simp [flags.envName]⟩) hlog hD $$ [Hproxy HD Hlb HF] [HΦ]
  · iunfold mainEnvOk
    iunfold etcdEnvClean
    unfold argTexts
    iframe
    iframe #
    ipureintro; exact henv
  · iexact HΦ

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
