/-
# gryff's servers' entry points (`gryffnet.go`'s `Master(d)`, `Replica(d, i)`; the kit's `KitServer.lean`'s
`serve`, over the deployment)

`Master(d)`: `WellFormed(d)` first (on a malformed deployment it returns at once), then net/rpc's codec
(`Register`), the master's port (`atoi(strings.Split(d.Master, ":")[1])`, `masterPort`),
`masterlib.NewMaster(len(d.Replicas), port)` and `Serve`. `Replica(d, i)`: the same check and `i <
len(d.Replicas)`, then the codec, replica `i`'s address split (`ipOf i`, `portNum i`),
`serverlib.RegisterWithMaster`, `gryff.NewReplica`, `rpc.Register` and `serverlib.Serve` at its port
plus 1000. The pieces are `Server/SpecsReq.lean`'s (`NewMaster.wp_req`, `Master.Serve.wp_req`,
`RegisterWithMaster.wp_req`, `Serve.wp_req`), `B/NewReplica.lean`'s `NewReplica_core`,
`B/Register.lean`'s `wp_Register_replica`, `Server/MasterBoot.lean`'s `wp_kit_Register`, and the boot's
D13 steps (`node_proph_intro`, `replica_ready_intro`). Net's and the codec's specs, `WellFormed`'s and
`atoi`'s are premises (linked at the top).
-/
module

public import Gryff.Proof.gryff.B.NewReplica
public import Gryff.Proof.gryff.B.Register
public import Gryff.Proof.gryff.Server.SpecsReq
public import Gryff.Proof.gryff.Server.RpcEnv
public import Gryff.Proof.gryff.Client.Defs
public import Gryff.Proof.gryff.examples.gryffnet.ServerSpec
public import Gryff.Spec.gryff.examples.gryffnet.WellFormed
public import Gryff.Spec.gryff.examples.gryffnet.atoi

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace gryff.examples.gryffnet

open Perennial.gryff Perennial.gryff.unitB
open gryff.boot (gryffGlobals bootProph)

/-! ## The addresses' parts -/

section addr
variable [Perennial.gryff.model.GrN] [GryffCfg]

theorem addr_split_facts {a : GoString} (h : addrOk a = true) :
    strings.split a go!":" = [gryff_dist.hostOf a, fmt.decimalNat (gryff_dist.portNat a)] ∧
    (∀ c ∈ fmt.decimalNat (gryff_dist.portNat a), isDigit c) ∧
    (fmt.decimalNat (gryff_dist.portNat a)).length ≤ 5 ∧
    decVal (fmt.decimalNat (gryff_dist.portNat a)) = gryff_dist.portNat a :=
  ⟨gryff_dist.split_addrOk h, decimalNat_digits _,
   decimalNat_length_port (gryff_dist.portNat_le h).2, decVal_decimalNat _⟩

end addr

section serve
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.model.GrN] [GryffCfg]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]
variable [gA : examples.gryffnet.Assumptions] [fa : src.fastrpc.Assumptions] [wire.BufioSpecs GF]
variable [binA : wire.BinaryVarintHyps GF]
variable [strconvA : strconv.Assumptions]
variable [io.Assumptions] [net.Assumptions] [netN.NetSpecs GF]
variable [strA : netN.StringsIndexHyp GF] [mathA : lib.MathPowHyp GF]
variable [net.rpc.Assumptions] [RA : RpcHttpAddr GF] [net.http.Assumptions] [randA : lib.RandSeedHyp GF]
variable [mA : gryff.src.masterlib.Assumptions] [sA : gryff.src.serverlib.Assumptions]
variable (wp_rfl : lib.io.ReadFull.specLt (GF := GF) (hG := hG))
variable (L : CodecLaws (GF := GF)) (RL : RcvLaws (GF := GF))
variable (wp_Call : net.rpc.Client.Call.spec (GF := GF) (hG := hG))
variable (wp_DialHTTP : net.rpc.DialHTTP.spec (GF := GF) (hG := hG))
variable (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG))
variable (wp_run : unitB.Replica.run.spec (GF := GF) (hG := hG))
variable (wp_Register : net.rpc.Register.spec_fresh (GF := GF) (hG := hG))
variable (wp_NewServer : net.rpc.NewServer.spec_owned (GF := GF) (hG := hG))
variable (wp_SRegister : net.rpc.Server.Register.spec_fresh (GF := GF) (hG := hG))
variable (wp_SHandleHTTP : net.rpc.Server.HandleHTTP.spec (GF := GF) (hG := hG))
variable (wp_HandleHTTP : net.rpc.HandleHTTP.spec (GF := GF) (hG := hG))
variable (wp_Serve : net.http.Serve.spec_rpc (GF := GF) (hG := hG))
variable (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
variable (wp_atoi : atoi.spec (GF := GF) (hG := hG))

set_option goose.wp.extras true

include wp_rfl L RL wp_Call wp_DialHTTP wp_SetCodec wp_run wp_Register wp_HandleHTTP wp_Serve
  wp_WellFormed wp_atoi in
theorem Replica.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : Replica.spec (GF := GF) (hG := hG) := by
  intro γ k v hk
  wp_start as ⟨#Hrepr, Hboot, %Hb, Hsh, Hglob, Hbp, Htok⟩
  have _hn3 := model.nR_le_three; have _hn2 := model.nR_two_le
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.net.rpc $$ []
  · iPkgInit
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hrepr' := Hrepr
  iunfold gryff_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨%HmD, #Hrs, -⟩
  ihave %Hrsl := ownSlice_len _ _ _ $$ Hrs
  have hnr := cfg_nr
  have hrlen : sint.Z v.Replicas'.len = model.nR := by
    have := Hrsl.1; rw [hnr] at this; word
  unfold serverBoot httpInitRes rpcInitRes
  icases Hboot with ⟨⟨Hmux, #Hhe⟩, ⟨Hboot, ⟨%γs, %γf, #Hds, Hsown⟩, #Hce, #Hcon⟩⟩
  unfold rpcBootRes
  icases Hboot with ⟨#Hsync, #Hmu, Hun, #Hinvreq⟩
  ihave #Hde : dialEnv (GF := GF) $$ []
  · ihave #Hhe0 := Hhe
    iunfold net.http.httpSrvEnv at Hhe0
    icases Hhe0 with ⟨#Hhe1, -⟩
    unfold dialEnv; iframe #; ipureintro; exact Hb.2
  wp_auto
  wp_apply (wp_WellFormed v GryffCfg.cfgD) $$ [Hrepr]
  · iframe #
  rw [decide_eq_true GryffCfg.cfgWF]
  wp_auto
  wp_if_destruct
  · exfalso; have := hrlen; word
  wp_apply (wp_kit_Register wp_SetCodec) $$ [Hun] as #Hcs
  · unfold rpcBootRes
    iframe; iframe #
  try wp_auto
  obtain ⟨hS, hD, hL, hV⟩ := addr_split_facts (portAddr_ok hk)
  have hsk : sint.Z (W64 (k : Int)) = (k : Int) := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) < sint.Z v.Replicas'.len by
    rw [hsk, hrlen]; omega)]
  wp_apply wp_load_slice_index v.Replicas' _ GryffCfg.cfgD.replicas _ (portAddr k) (by word) $$ [] as -
  · iframe #; ipureintro; rw [hsk, Int.toNat_natCast]; exact portAddr_get hk
  wp_apply strings.wp_Split _ _ (by decide) as %spl ⟨Hspl, -⟩
  rw [hS]
  ihave %Hsl := ownSlice_len _ _ _ $$ Hspl
  have hslen : sint.Z spl.len = 2 := by simp at Hsl; word
  rw [if_pos (by rw [hslen]; decide)]
  icases ownSlice_elem_acc (sint.Z (W64 1)) _ _ _ _ (by decide) (by rfl) $$ Hspl
    with ⟨He1, Hback1⟩
  wp_auto
  wp_apply (wp_atoi _ hD hL)
  ihave Hspl := Hback1 $$ %_ He1
  rw [hV]
  have hsp : [gryff_dist.hostOf (portAddr k), fmt.decimalNat (gryff_dist.portNat (portAddr k))].set
      (sint.Z (W64 1)).toNat (fmt.decimalNat (gryff_dist.portNat (portAddr k))) =
      [gryff_dist.hostOf (portAddr k), fmt.decimalNat (gryff_dist.portNat (portAddr k))] := rfl
  rw [hsp]
  try wp_auto
  -- the node's prediction (D13), then `RegisterWithMaster`
  unfold serverShare
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  icases Hsh with ⟨#Hns, #Hinvs, Hstart, Hbres⟩
  unfold replicaBootRes
  icases Hbres with ⟨Hpt, Hclaim⟩
  ihave #Hpi := sharedInvs_proto γ $$ Hinvs
  iunfold protoInvs at Hpi
  icases Hpi with ⟨#Hg, -⟩
  unfold bootProph
  icases Hbp with ⟨%p, %pvs, Htp, Hpr⟩
  iapply fupd_wp
  imod node_proph_intro γ k p pvs $$ [Hpt Htp Hpr] with ⟨Hnp, %ws, #Hws⟩
  · iframe; iframe #
  imodintro
  unfold replicaStartRes deployRegResDef
  icases Hstart with ⟨#Hdep, %Hw⟩
  icases ownSlice_elem_acc (sint.Z (W64 0)) (gryff_dist.hostOf (portAddr k)) _ _ _ (by decide) (by rfl)
    $$ Hspl with ⟨Hh0, -⟩
  rw [if_pos (by rw [hslen]; decide)]
  wp_auto
  ihave #Hsrv : isPkgInit (PROP := IProp GF) pkg_id.gryff.src.serverlib $$ []
  · iPkgInit
  have hpn : W64 ((gryff_dist.portNat (portAddr k) : Nat) : Int) = portNum k := rfl
  have hip : gryff_dist.hostOf (portAddr k) = ipOf k := rfl
  rw [hpn, hip, HmD, show GryffCfg.cfgD.master = masterRpcAddr from rfl]
  ihave Hrr : replicaRegRes γ k $$ []
  · unfold replicaRegRes deployRegResDef; iframe #; ipureintro; exact Hw
  wp_apply (RegisterWithMaster.wp_req L wp_Call wp_DialHTTP γ k ws hk) $$ [Hrr]
    as %id %nsl %nodes ⟨Hnsl, #Hras⟩
  · iframe; iframe #
  iapply fupd_wp
  imod replica_ready_intro γ k id nodes $$ [Hclaim Hnp] with Hready
  · iframe; iframe #
  imodintro
  ihave #Hgry : isPkgInit (PROP := IProp GF) pkg_id.gryff.src.gryff $$ []
  · iPkgInit
  ihave #Hrl : □ ([∗list] j ∈ List.range model.nR, replicaLis γ j) $$ []
  · unfold netShare; icases Hns with ⟨#H, -⟩; imodintro; iexact H
  wp_apply (NewReplica_core wp_rfl wp_run L RL γ k id nsl nodes hk) $$ [Hnsl Hready Hglob]
    as %rep ⟨Hrok, %ρ, %kr, %Hkr, Hisr⟩
  · iframe; iframe #
  wp_apply (wp_Register_replica wp_Register γ γs γf rep) $$ [Hrok Hsown] as %err Hr
  · iframe; iframe #
  icases Hr with (⟨%He, #Hsreg⟩ | %He)
  · subst He
    wp_auto
    ihave #Hse : net.rpc.srvEnv (GF := GF) $$ []
    · unfold net.rpc.srvEnv; iframe #
    ihave Hrr2 : replicaRegRes γ k $$ []
    · unfold replicaRegRes deployRegResDef; iframe #; ipureintro; exact Hw
    ihave #Hdsa := net.rpc.defaultServerO_any γs γf $$ Hds
    wp_apply (Serve.wp_req wp_HandleHTTP wp_Serve γ k (portNum k + W64 1000) γs hk
        (sint_portNum_rpc hk)) $$ [Hmux Hrr2 Htok]
    · iframe; iframe #
      ipureintro; exact Hb.1
    iapply HΦ; itrivial
  · rcases err with _ | _
    · wp_auto
      iapply HΦ; itrivial
    · exact absurd rfl He

include L RL wp_Call wp_DialHTTP wp_SetCodec wp_NewServer wp_SRegister wp_SHandleHTTP wp_Serve
  wp_WellFormed wp_atoi in
theorem Master.wp_proof [HasExt reflectExt] : Master.spec (GF := GF) (hG := hG) := by
  intro γ v
  wp_start as ⟨#Hrepr, Hboot, %Hb, Hsh, Htok⟩
  have _hn3 := model.nR_le_three; have _hn2 := model.nR_two_le
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.net.rpc $$ []
  · iPkgInit
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hrepr' := Hrepr
  iunfold gryff_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨%HmD, #Hrs, -⟩
  ihave %Hrsl := ownSlice_len _ _ _ $$ Hrs
  have hnr := cfg_nr
  have hrlen : v.Replicas'.len = W64 (model.nR : Int) := by
    have := Hrsl.1; rw [hnr] at this; have := Hrsl.2; have := model.nR_le_three; word
  unfold serverBoot httpInitRes rpcInitRes
  icases Hboot with ⟨⟨Hmux, #Hhe⟩, ⟨Hboot, -, #Hce, #Hcon⟩⟩
  unfold rpcBootRes
  icases Hboot with ⟨#Hsync, #Hmu, Hun, #Hinvreq⟩
  ihave #Hde : dialEnv (GF := GF) $$ []
  · ihave #Hhe0 := Hhe
    iunfold net.http.httpSrvEnv at Hhe0
    icases Hhe0 with ⟨#Hhe1, -⟩
    unfold dialEnv; iframe #; ipureintro; exact Hb.2
  wp_auto
  wp_apply (wp_WellFormed v GryffCfg.cfgD) $$ [Hrepr]
  · iframe #
  rw [decide_eq_true GryffCfg.cfgWF]
  wp_auto
  wp_apply (wp_kit_Register wp_SetCodec) $$ [Hun] as #Hcs
  · unfold rpcBootRes
    iframe; iframe #
  try wp_auto
  obtain ⟨hS, hD, hL, hV⟩ := addr_split_facts masterRpcAddr_ok
  rw [HmD]
  wp_apply strings.wp_Split _ _ (by decide) as %spl ⟨Hspl, -⟩
  rw [show GryffCfg.cfgD.master = masterRpcAddr from rfl, hS]
  ihave %Hsl := ownSlice_len _ _ _ $$ Hspl
  have hslen : sint.Z spl.len = 2 := by simp at Hsl; word
  try wp_auto
  rw [if_pos (by rw [hslen]; decide)]
  icases ownSlice_elem_acc (sint.Z (W64 1)) _ _ _ _ (by decide) (by rfl) $$ Hspl
    with ⟨He1, -⟩
  wp_auto
  wp_apply (wp_atoi _ hD hL)
  rw [hV, hrlen]
  rw [show W64 ((gryff_dist.portNat masterRpcAddr : Nat) : Int) = masterPort from rfl]
  unfold serverShare
  simp only [↓reduceIte]
  icases Hsh with ⟨#Hns, #Hinvs, Hstart⟩
  ihave #Hse : net.rpc.srvEnv (GF := GF) $$ []
  · unfold net.rpc.srvEnv; iframe #
  ihave #Hml : isPkgInit (PROP := IProp GF) pkg_id.gryff.src.masterlib $$ []
  · iPkgInit
  wp_apply (NewMaster.wp_req L RL wp_Call wp_DialHTTP wp_NewServer wp_SRegister wp_SHandleHTTP γ)
      $$ [Hstart Hmux] as %m Hm
  · iframe; iframe #
    ipureintro; exact Hb.1
  try wp_auto
  wp_apply (Master.Serve.wp_req wp_Serve γ m) $$ [Hm Htok]
  · iframe
  try wp_auto
  iapply HΦ; itrivial

end serve

section bad
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]
variable [gA : examples.gryffnet.Assumptions] [net.rpc.Assumptions] [net.http.Assumptions]
variable (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))

set_option goose.wp.extras true

include wp_WellFormed in
theorem Master.wp_proof_bad : Master.specBad (GF := GF) (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply (wp_WellFormed v D) $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ; itrivial

include wp_WellFormed in
theorem Replica.wp_proof_bad : Replica.specBad (GF := GF) (hG := hG) := by
  intro v D i hD
  wp_start as #Hrepr
  ihave %Hl := gryff_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply (wp_WellFormed v D) $$ [Hrepr]
  · iframe #
  by_cases hW : D.WF
  · rw [decide_eq_true hW]
    have hi : D.replicas.length ≤ uint.nat i := by
      rcases hD with h | h
      · exact absurd hW h
      · exact h
    have hle : uint.Z v.Replicas'.len ≤ uint.Z i := by
      obtain ⟨h1, h2, -, -⟩ := Hl
      simp only [gryff_dist.Deployment.nr] at h1
      word
    wp_auto
    wp_if_destruct
    · iapply HΦ; itrivial
    · exfalso; exact Hif hle
  · rw [decide_eq_false hW]
    wp_auto
    iapply HΦ; itrivial

end bad

end gryff.examples.gryffnet

end Perennial
