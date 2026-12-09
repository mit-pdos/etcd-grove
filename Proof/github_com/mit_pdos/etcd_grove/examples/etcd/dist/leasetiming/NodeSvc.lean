/-
Lean-first (no Rocq counterpart).

The proof of `Node.specSvc` (`Spec/.../leasetiming/NodeSvc.lean`): no endpoints, return; else `Rotate(eps, c)`
(`Rotate.spec`) and `NewClients` of the rotated endpoints (the share's address facts and plainness hold of any
rotation, `membersAt_rotateL'`, `plainEndpoints_rotateL'`); on a client, `ServeClient` of the machines' service at
the share's address with the codec (`Codec.spec`: `doCodecOk`, whose first part is `wireOk`), the operation
(`CacheOp.spec`/`WriterOp.spec`: the service's `svcOp` over their system's resource) and the system the closure makes
(the fresh cache, or the client), which the operation's spec turns into that resource.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeSvc
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.WriterOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Attempt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Rotate
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

theorem Node.wp_proofSvc (upd : LtUpd GF) (N : DistView → IProp GF)
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.spec (GF := GF) (hG := hG))
    (wp_Rotate : Rotate.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Attempt : Attempt.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := Input) (O := Output))
    (hCache : CacheOp.spec (GF := GF) (hG := hG) upd N)
    (hWriter : WriterOp.spec (GF := GF) (hG := hG) upd N) :
    Node.specSvc (GF := GF) (hG := hG) upd N := by
  intro hNtie hS3 c caches addr eps epsL maxTTL hc0 hclen
  wp_start as ⟨Hlt, #Heps, %htb, Hpre⟩
  iunfold ltNodePre at Hpre
  icases Hpre with ⟨%Γ, %Hp, #Hm, #Hsa, HN⟩
  obtain ⟨hvok, hpl, hV⟩ := Hp
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Heps
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  wp_apply (wp_Rotate eps DFrac.discard epsL c) $$ [] as %out ⟨-, Hout⟩
  · iframe #
    ipureintro
    intro _
    exact ⟨hc0, hclen⟩
  wp_apply wp_NewNop as %lg #Hlg
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hout with #Hout
  imodintro
  have hpl' := plainEndpoints_rotateL' hpl (sint.nat c)
  ihave #Hm' := membersAt_rotateL' (hG := hG) Γ epsL (sint.nat c) $$ Hm
  wp_apply (wp_NewClients out (rotateL epsL (sint.nat c)) lg (Classical.choice hV) htb hpl') $$ [$Hlt]
    as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · -- no client: `Node` returns
    obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hcerr
  ihave #Hcli : ltClient (hG := hG) Γ (rotateL epsL (sint.nat c)) (Classical.choice hV) cl $$ []
  · iunfold ltClient
    iframe #
  wp_auto
  ipersist cli
  wp_if_destruct
  · -- a cache machine
    ihave ⟨HN, %htie⟩ := persistent_entails_left (hNtie Γ) $$ HN
    imod (hCache Γ addr _ _ cl hvok htie hS3) $$ [HN] with ⟨%tok, #Hop, Hnew⟩
    · iframe #; iexact HN
    (try wp_auto)
    wp_apply (wp_Codec (upd Γ)) as %cd #Hcd
    iunfold doCodecOk at Hcd
    icases Hcd with ⟨#Hw, -⟩
    wp_apply wp_Attempt maxTTL as %d %-
    wp_apply (wp_ServeClient (ltSvc (upd Γ)).toRSvc c addr _ _ cd d tok) $$ [Hlt Hnew] as ⟨⟩
    iframe #
    iintro %Φr HΦr
    wp_auto
    wp_apply (wp_map_make1 (K := GoString) (V := Loc)) as %m Hmap
    (try wp_auto)
    wp_alloc cc as Hcc
    (try wp_auto)
    iapply HΦr
    iapply Hnew $$ Hlt
    iunfold newCacheAt
    iframe
  · -- a writer machine
    imod (hWriter Γ addr _ _ cl hvok) $$ [HN] with ⟨%tok, #Hop, Hnew⟩
    · iframe #; iexact HN
    (try wp_auto)
    wp_apply (wp_Codec (upd Γ)) as %cd #Hcd
    iunfold doCodecOk at Hcd
    icases Hcd with ⟨#Hw, -⟩
    wp_apply wp_Attempt maxTTL as %d %-
    wp_apply (wp_ServeClient (ltSvc (upd Γ)).toRSvc c addr _ _ cd d tok) $$ [Hlt Hnew] as ⟨⟩
    iframe #
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    iapply Hnew
    iexact Hlt

end proof

end leasetiming
end EtcdGrove
end Perennial
