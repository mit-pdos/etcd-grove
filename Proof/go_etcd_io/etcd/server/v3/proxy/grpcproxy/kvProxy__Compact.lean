/- Verify the translated Compact handler through the client, cache and
gauge interfaces, including both values of the Physical flag. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Compact

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode EtcdPb

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem kvProxy.Compact.wp_proof
    (wp_physical : WithCompactPhysical.spec (GF := GF) (hG := hG)) :
    kvProxy.Compact.spec (GF := GF) (hG := hG) := by
  intro p ctx q r Q
  wp_start as ⟨#Hr, Hcalls⟩
  iunfold compactReqRoC at Hr
  iunfold compactReqCells at Hr
  iunfold compactReqFields at Hr
  icases Hr with ⟨-, ⟨#Hrev, #Hphys⟩, -⟩
  iunfold compactCalls at Hcalls
  icases Hcalls with ⟨%c, %g, %v, %P, %A, %I, #Hcache, #Hkv, #Hg, #Hset,
    HP, Hclient, Hcompact, Hsize⟩
  iunfold prometheus.metric.gaugeSetSpec at Hset
  ihave #HpkgV3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_auto
  wp_join iprop(∃ sl : GoSlice, opts_ptr ↦ sl ∗ compactOptions sl r.physical)
    at (if: _ then _ else _) with [opts] as ⟨%sl, opts, Hopts⟩
  · cases r.physical
    · wp_auto
      wp_join_done
      iexists slice.nil
      iframe opts
      simp only [compactOptions, Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    wp_auto
    wp_apply wp_physical $$ [$HpkgV3] as %f Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    ihave Hnil := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
    ihave Hcap := ownSliceCap_nil (V := GoFunc) (GF := GF)
    wp_apply wp_slice_append (V := GoFunc) slice.nil [] _ [f] (DFrac.own 1)
      $$ [$Hnil $Hcap $Hlit] as %s ⟨Hs, -, -⟩
    try wp_auto
    wp_join_done
    iexists s
    iframe opts
    simp only [compactOptions, ↓reduceIte]
    iexists f
    iframe Hf
    iExactEq Hs; rfl
  wp_apply Hclient $$ %sl [$HP $Hopts] as %resp %err Hres
  wp_join iprop(p_ptr ↦ p ∗ I resp err) at (if: _ then _ else _) with [p r Hres Hcompact] as ⟨p, HI⟩
  · icases Hres with (⟨%he, HA⟩ | ⟨%hne, HI⟩)
    · subst err
      wp_auto
      wp_apply Hcompact $$ %resp [$HA] as HI
      wp_join_done
    cases err
    case nil => exact absurd rfl hne
    wp_auto
    wp_join_done
  wp_apply Hsize $$ %resp %err [$HI] as %n HQ
  wp_apply Hset
  iapply HΦ
  iexact HQ

end Perennial.EtcdGrove.grpcproxy
