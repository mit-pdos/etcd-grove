/-
Lean-first (no Rocq counterpart).

The proof of `CacheOp.spec` (`Spec/.../leasetiming/CacheOp.lean`) at class T's slot update `ltUpd γ ltEop` and node
share `ltNodeShare γ` (`notes/lease-timing-scw-proof.md`, Phase 5, "Session 13"): the system's resource is a cache with
the level token and its lease-side resource (`tok sys := ∃ c, ⌜sys = c⌝ ∗ levelTok 0 ∗ cacheRes γ Γ c`), which `Node`'s
fresh cache gives: its fields read-only, its empty map, the share's node invariant, and the machine's client, a lease
client of the endpoints (`leaseClientAtL_of_members`, its `Lease` field from `isNewClient`). By the input's kind:

- Get, Put: `cache.get.spec`/`cache.put.spec`, which take the slot update and answer `Φ o` or the unknown output;
- Renew, Release: `cache.renew.spec`/`cache.release.spec` (an output with an empty value), then the slot update fired at
  the output (`ltNode_fireKeep`, `baseStep_other`: the model keeps the state at a kind other than Get and Put);
- Idle, and every other kind: the zero `Output`, the slot update fired at once.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__get
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__put
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__renew
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__release
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.idle
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeOps

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client etcd_dist etcd_dist.view Clock
open go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- An output with an empty value is small: the model keeps the state at a kind other than Get and Put. -/
theorem baseStep_other_empty (st : Base) (i : Input) (o : Output) (hk0 : i.Kind' ≠ W64 0)
    (hk1 : i.Kind' ≠ W64 1) (hv : o.Val' = go!"") : baseStep st i o st :=
  baseStep_other st i o hk0 hk1 (by
    have hz : o.Val'.length = 0 := by rw [hv]; rfl
    simp [outputBytes, encBool, encU64_length, encStr, hz])

set_option maxHeartbeats 3200000 in
theorem CacheOp.wp_proof (γ : LtNames)
    (wp_get : cache.get.spec (GF := GF) (hG := hG))
    (wp_put : cache.put.spec (GF := GF) (hG := hG))
    (wp_renew : cache.renew.spec (GF := GF) (hG := hG))
    (wp_release : cache.release.spec (GF := GF) (hG := hG))
    (wp_idle : idle.spec (GF := GF) (hG := hG)) :
    CacheOp.spec (GF := GF) (hG := hG) (fun _ => ltUpd γ ltEop) (ltNodeShare γ) := by
  intro Γ a eps V cl hvok hS3
  iintro ⟨#Hpkg, #Hcl, HN, #Htie⟩
  iunfold ltNodeShare at HN
  icases HN with ⟨⟨%γn, #Hinv⟩, -⟩
  ihave #Hcl' := Hcl
  iunfold ltClient at Hcl'
  icases Hcl' with ⟨#Hnc, #Hnp, #Hm⟩
  ihave #Hnc' := Hnc
  iunfold isNewClient at Hnc'
  icases Hnc' with ⟨-, -, -, -, ⟨%lp, #Hlf, -⟩, -⟩
  ihave #Hlc := leaseClientAtL_of_members cl lp eps V Γ $$ [Hnc Hnp Hlf Hm]
  · iframe #
  imodintro
  iexists (fun sys => iprop(∃ c : Loc, ⌜sys = interface.mkOk
      (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty) #c⌝ ∗
      levelTok 0 ∗ |==> cacheRes γ Γ c))
  isplitl []
  rotate_left
  · ------------------------------------------------------------------------------------------------
    -- `Node`'s fresh cache
    dsimp only
    iintro %c %m Hlt Hnew
    iexists c
    iframe Hlt
    isplitl []
    · ipureintro; rfl
    iunfold newCacheAt at Hnew
    icases Hnew with ⟨Hc, Hmap⟩
    iStructNamedPrefix Hc "C"
    ipersist Ccli
    ipersist Cents
    imodintro
    iunfold cacheRes
    iexists γn, cl, m, ∅, lp, eps, V
    iframe Hmap
    iframe #
    iapply BigSepM.bigSepM_empty.2
    iempintro
  unfold svcOp
  iintro %sys %x %i %Φ
  dsimp only [ltSvc]
  iintro !> %Φr ⟨⟨%c, %Hsys, Hlt, Hc⟩, %Hx, Hupd, -⟩ HΦr
  subst Hsys
  subst Hx
  iapply fupd_wp
  imod Hc
  imodintro
  wp_func_call
  wp_call
  wp_auto
  wp_if_destruct
  · ----------------------------------------------------------------------------------------------
    -- Get
    have hk0 : i.Kind' = W64 0 := Hif
    wp_apply (wp_get γ c Γ i Φ hvok hS3 hk0) $$ [Hlt Hc Hupd Htie] as %o ⟨Hlt, Hc, Ho⟩
    · iframe Hlt Hc Hupd
      try iframe #
    (try wp_auto)
    iapply HΦr
    isplitl [Hlt Hc]
    · iexists c
      iframe Hlt
      isplitl []
      · ipureintro; rfl
      imodintro
      iexact Hc
    icases Ho with (HΦo | %Hunk)
    · ileft
      iexists o
      iframe HΦo
      ipureintro; rfl
    · iright
      subst Hunk
      ipureintro; rfl
  wp_if_destruct
  · ----------------------------------------------------------------------------------------------
    -- Put
    have hk1 : i.Kind' = W64 1 := Hif
    wp_apply (wp_put γ c Γ i Φ hvok hS3 hk1) $$ [Hlt Hc Hupd Htie] as %o ⟨Hlt, Hc, Ho⟩
    · iframe Hlt Hc Hupd
      try iframe #
    (try wp_auto)
    iapply HΦr
    isplitl [Hlt Hc]
    · iexists c
      iframe Hlt
      isplitl []
      · ipureintro; rfl
      imodintro
      iexact Hc
    icases Ho with (HΦo | %Hunk)
    · ileft
      iexists o
      iframe HΦo
      ipureintro; rfl
    · iright
      subst Hunk
      ipureintro; rfl
  have hk0' : i.Kind' ≠ W64 0 := by assumption
  have hk1' : i.Kind' ≠ W64 1 := by assumption
  iunfold ltUpd at Hupd
  icases Hupd with ⟨%hin, Hupd⟩
  simp only [ltIsWrite, hk0', decide_false, Bool.not_false, ↓reduceIte]
  wp_if_destruct
  · ----------------------------------------------------------------------------------------------
    -- Renew: the call, then the slot update fired at its output
    iapply wp_fupd
    wp_apply (wp_renew γ c Γ i hvok hS3) $$ [Hlt Hc] as %o ⟨Hlt, Hc, %Hov⟩
    · iframe Hlt Hc
      try iframe #
    imod ltNode_fireKeep γ γn Γ i o Φ (fun st => baseStep_other_empty st i o hk0' hk1' Hov) $$ Hinv Hupd
      with HΦo
    imodintro
    iapply HΦr
    isplitl [Hlt Hc]
    · iexists c
      iframe Hlt
      isplitl []
      · ipureintro; rfl
      imodintro
      iexact Hc
    ileft
    iexists o
    iframe HΦo
    ipureintro; rfl
  wp_if_destruct
  · ----------------------------------------------------------------------------------------------
    -- Release: the call, then the slot update fired at its output
    iapply wp_fupd
    wp_apply (wp_release γ c Γ i hvok) $$ [Hlt Hc] as %o ⟨Hlt, Hc, %Hov⟩
    · iframe Hlt Hc
      try iframe #
    imod ltNode_fireKeep γ γn Γ i o Φ (fun st => baseStep_other_empty st i o hk0' hk1' Hov) $$ Hinv Hupd
      with HΦo
    imodintro
    iapply HΦr
    isplitl [Hlt Hc]
    · iexists c
      iframe Hlt
      isplitl []
      · ipureintro; rfl
      imodintro
      iexact Hc
    ileft
    iexists o
    iframe HΦo
    ipureintro; rfl
  ------------------------------------------------------------------------------------------------
  -- Idle, and the other kinds: the zero output, the slot update fired at once
  iapply fupd_wp
  imod ltNode_fireKeep γ γn Γ i (zero_val Output) Φ
    (fun st => baseStep_other_empty st i _ hk0' hk1' rfl) $$ Hinv Hupd with HΦo
  imodintro
  wp_if_destruct
  · wp_apply wp_idle
    (try wp_auto)
    iapply HΦr
    isplitl [Hlt Hc]
    · iexists c
      iframe Hlt
      isplitl []
      · ipureintro; rfl
      imodintro
      iexact Hc
    ileft
    iexists zero_val Output
    iframe HΦo
    ipureintro; rfl
  · iapply HΦr
    isplitl [Hlt Hc]
    · iexists c
      iframe Hlt
      isplitl []
      · ipureintro; rfl
      imodintro
      iexact Hc
    ileft
    iexists zero_val Output
    iframe HΦo
    ipureintro; rfl

end proof

end leasetiming
end EtcdGrove
end Perennial
