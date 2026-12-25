/-
The proof of `etcdmain.Main` (`Spec/go_etcd_io/etcd/server/v3/etcdmain/Main.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.Main
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2
public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- `checkSupportArch()` on amd64: it makes a logger and returns. -/
private theorem wp_checkSupportArch (wp_CreateLogger : logutil.CreateDefaultZapLogger.spec (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil }}
      (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.checkSupportArch)) (Val #()))
    {{ RET #(); True }} := by
  wp_start
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_CreateLogger _ $$ Hpkg as %lg -
  try wp_auto
  iapply HΦ
  itrivial

theorem etcdmain.Main.wp_proof (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
    (lvl : GoString) (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir)
    (wp_CreateLogger : logutil.CreateDefaultZapLogger.spec (GF := GF) (hG := hG))
    (wp_start_ : etcdmain.startEtcdOrProxyV2.spec (GF := GF) (hG := hG) P F lvl sets R qc D) :
    etcdmain.Main.spec (GF := GF) (hG := hG) P F lvl sets R qc D := by
  intro argsSl prog dir g σ0 hargs hst hver henv hP hproxy
  wp_start as ⟨#Hlvl, #Hos, #HR, HD, Hraft, Hown, HF, #Hargs⟩
  ihave #Hlu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_checkSupportArch wp_CreateLogger $$ Hlu
  try wp_auto
  ihave %hlen := ownSlice_len _ _ _ $$ Hargs
  by_cases hs : sint.Z (W64 1) < sint.Z argsSl.len
  · rw [decide_eq_true hs]
    try wp_auto
    cases sets with
    | nil => exfalso; have := hlen.1; simp only [List.map_nil, List.length_singleton] at this; word
    | cons a tl =>
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index _ _ _ _ (flag.argText a.name a.text) (by word) $$ [] as -
      · isplitr
        · iexact Hargs
        ipureintro; rfl
      try wp_auto
      have h1 : flag.argText a.name a.text ≠ go!"grpc-proxy" := by
        intro h; have h' := congrArg (·[0]?) h; exact absurd (show some (W8 45) = _ from h') (by decide)
      have h2 : flag.argText a.name a.text ≠ go!"gateway" := by
        intro h; have h' := congrArg (·[0]?) h; exact absurd (show some (W8 45) = _ from h') (by decide)
      rw [decide_eq_false h1]
      try wp_auto
      rw [decide_eq_false h2]
      try wp_auto
      wp_apply wp_start_ argsSl prog dir g σ0 hargs hst hver henv hP hproxy $$ [HD Hraft Hown HF] as %v Hf
      · iframe #; iframe
      iexfalso; iexact Hf
  · rw [decide_eq_false hs]
    try wp_auto
    wp_apply wp_start_ argsSl prog dir g σ0 hargs hst hver henv hP hproxy $$ [HD Hraft Hown HF] as %v Hf
    · iframe #; iframe
    iexfalso; iexact Hf

end proof

end EtcdGrove
end Perennial
