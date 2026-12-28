/- Lean-first. I-F, I-S, I-B. Finish the backend open once the database name is durable. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section check
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Perennial.EtcdGrove.Robust (dataBkPath) in
/-- I-F, I-B. Check the backend name on code's share of the snapshot directory. The
result distinguishes an absent database from a present database with empty contents. -/
theorem bornExistHalf
    (hEx : bootstrapBackend.existHalfIff.law (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (js : Ino) (hs : NamesH)
    (odb : Option backend.Data) (D0 : backend.Data)
    (hname : hs.cur !! go!"db" = none ↔ odb = none)
    (hdata : odb = some D0 ∨ (odb = none ∧ D0 = ∅)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗
      ⌜(b = false → D0 = ∅) ∧ (b = true → odb ≠ none)⌝ }} := by
  iintro %Φ Hp HΦ
  wp_apply (hEx (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) $$ [Hp] as %b ⟨Hf, %hb⟩
  · iexact Hp
  iapply HΦ
  iframe Hf
  ipureintro
  have h := (hb (config.snapDirOf cfg.DataDir') go!"db" rfl (by unfold NameOk; decide)).trans hname
  constructor
  · intro hf
    rcases hdata with he | ⟨-, he⟩
    · exact absurd (he.symm.trans (h.mp hf)) (by simp)
    · exact he
  · intro ht hn
    exact Bool.noConfusion (ht.symm.trans (h.mpr hn))

open Perennial.EtcdGrove.Robust (dataBkPath) in
/-- I-F, I-B. Restart variant of `bornExistHalf`: when `odb = some D0`, `fileutil.Exist`
always returns `true` (`XE b := ⌜b = true⌝`). -/
theorem bornExistHalf_trueR
    (hEx : bootstrapBackend.existHalfIff.law (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (js : Ino) (hs : NamesH)
    (D0 : backend.Data)
    (hname : hs.cur !! go!"db" = none ↔ (some D0 : Option backend.Data) = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗
      ⌜(b = false → D0 = ∅) ∧ (b = true → (some D0 : Option backend.Data) ≠ none)⌝ ∗ ⌜b = true⌝ }} := by
  iintro %Φ Hp HΦ
  wp_apply (hEx (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) $$ [Hp] as %b ⟨Hf, %hb⟩
  · iexact Hp
  iapply HΦ
  iframe Hf
  have h := (hb (config.snapDirOf cfg.DataDir') go!"db" rfl (by unfold NameOk; decide)).trans hname
  have hbt : b = true := by
    cases b with
    | false => exact absurd (h.mp rfl) (by simp)
    | true => rfl
  isplitr
  · ipureintro
    refine ⟨fun hf => absurd (hf.symm.trans hbt) (by decide), fun _ => by simp⟩
  · ipureintro; exact hbt

end check

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

end Perennial.EtcdGrove.etcd_dist.Skel
