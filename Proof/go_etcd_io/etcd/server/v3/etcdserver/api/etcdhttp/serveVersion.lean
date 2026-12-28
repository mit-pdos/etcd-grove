/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/serveVersion.lean`.
Lean-first (no Rocq counterpart); #85 (2026-12-04).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.allowMethod
public import Spec.encoding.json.MarshalVersionsPtr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

set_option maxHeartbeats 4000000 in
theorem etcdhttp.serveVersion.wp_proof
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hAllow : etcdhttp.allowMethod.spec (GF := GF) (hG := hG))
    (hMarshal : encoding.json.MarshalVersionsPtr.spec (GF := GF) (hG := hG)) :
    etcdhttp.serveVersion.spec (GF := GF) (hG := hG) := by
  intro H a wi r R γk rd cv sv Hproto Hpath
  wp_start as ⟨#HR, Hw, Hhd⟩
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Pjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Pver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗
        globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
        (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
        (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Pver
  icases Hvi with ⟨#HV, -⟩
  wp_auto
  -- `allowMethod(w, r, "GET")`
  have Hallow : R.meth ≠ go!"GET" →
      (⊢ (H.proto a).resp R γk (W64 405) (go!"Method Not Allowed" ++ [W8 10])) ∧
      (H.proto a).rhdr R (http.hdrSet [] go!"Allow" go!"GET") ∧
      http.respHdrsOk (http.hdrSet [] go!"Allow" go!"GET") := by
    intro _
    refine ⟨Hproto.1 R γk _ _ Hpath (by decide) (versionsBodyOk_of_cons _ _ (by decide) (by decide)), Hproto.2 R _ Hpath ?_, ?_⟩
    · intro kv hkv; simp [http.hdrSet] at hkv; subst hkv
      exact List.mem_map_of_mem (show go!"Allow" ∈ [go!"Allow", go!"Content-Type"] by decide)
    · exact http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)
  wp_apply (hAllow H a wi r R γk rd [] go!"GET" Hallow) $$ [$Hw $Hhd] as %ok Hres
  all_goals try (iframe #)
  icases Hres with (⟨%Hok, Hw, Hhd⟩ | ⟨%Hok, Hw⟩)
  · obtain ⟨rfl, Hm⟩ := Hok
    try wp_auto
    -- `w.Header().Set("Content-Type", "application/json")`
    wp_apply hRespHeader _ wi [] rfl $$ [$Hhd] as %hm ⟨Hhm, Hhcl⟩
    wp_apply hHeaderSet hm [] $$ [$Hhm] as Hhm
    ihave Hhd := Hhcl $$ Hhm
    try wp_auto
    -- `json.Marshal(&vs)`
    wp_apply (hMarshal _ (DFrac.own 1) _) $$ [$vs] as %sl ⟨Hvs, Hsl⟩
    try wp_auto
    -- `w.Write(b)`
    wp_apply hWrite H _ wi a R γk none [] _ _ (DFrac.own 1) rfl $$ [$Hw Hhd $Hsl]
      as %n %werr ⟨%k, -, Hw, -⟩
    · isplitr
      · imodintro
        simp only [Option.getD_none, List.nil_append]
        iapply (Hproto.1 R γk (W64 200) (version.versionsJson ⟨go!"3.8.0-alpha.0", cv, sv⟩) Hpath (by decide)
          (etcdhttp.versionsBodyOk_versionsOf cv sv))
      simp only [http.hdrsReady]
      iexists _; iframe
      ipureintro
      refine ⟨Hproto.2 R _ Hpath ?_, ?_⟩
      · intro kv hkv; simp [http.hdrSet] at hkv; subst hkv
        exact List.mem_map_of_mem (show go!"Content-Type" ∈ [go!"Allow", go!"Content-Type"] by decide)
      · exact http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)
    try wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact Hm
    iexists k
    simp only [Option.getD_none, List.nil_append]
    unfold etcdhttp.versionsOf
    iexact Hw
  · obtain ⟨rfl, Hm⟩ := Hok
    try wp_auto
    iapply HΦ
    ileft
    iframe
    ipureintro; exact Hm

end proof

end EtcdGrove
end Perennial
