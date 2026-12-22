/-
The client machines and the orchestrator (`epaxosnet.go`'s `Client(d, c)`, `Orch(d)`, `start`,
`attempt`; until 2026-12-01 the kit's `Client(c)`, `Orch()`), in paxos's shape
(`paxosnet/KitProof.lean`): the callees' specs (`WellFormed`, `Op`, `Model`, `Codec`, `Gen`,
remote's `ServeClient` and `Check`, `time.Sleep`, `time.Now`, `time.Since`) are theorem arguments,
discharged by the links.

* `Client(d, c)`: `WellFormed(d)` (true: `EpCfg.cfgWF`) and `c < len(d.Clients)`; remote's `newClient`
  returns the replicas' slice `d.Replicas` (read-only, `tok sys` says which: a pure fact). `op`
  sleeps what is left of `start(len(reps))` (a random delay) since `t0` (`Client`'s `time.Now()`,
  written once: read-only), then is `Op` on the slice; its update is remote's `lin` through
  `lin_opU`, and an answer's bytes are below `2 ^ 16` (`Op.spec`), so `epR_ov` applies.
* `Orch(d)`: `WellFormed(d)`, then remote's `Check` at `d.Clients`, whose premises on the store
  (`PendDec (epR γ) epS`, the outputs' bytes injective) are `ModelDefs.lean`'s `epS_pendDec`,
  `epR_encOut_inj`.
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Orch
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Client
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.WellFormed
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ModelDefs
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.OpDefs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient
public import Perennial.Spec.time.Sleep
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Proof.math.rand.IntnPos

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote
  github_com.imdea_software.swiftpaxos_epaxos github_com.imdea_software.swiftpaxos_epaxos.kvs

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [package_sem' : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [master.Assumptions] [epaxos.Assumptions] [log.Assumptions] [net.http.Assumptions]
variable [ρ : RemoteGS] [bvi : go.BasicIntoValInj]

local notation "kpkg" => pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

set_option goose.wp.extras true

/-- `attempt()`: some duration. -/
theorem attempt.wp_proof :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.attempt))
        (Val #()))
    {{ (d : w64), RET #d; True }} := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

/-- `start(n)`: some duration (StartMs and a random stagger), for the `N` replicas. -/
theorem wp_startDelay :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.start))
        (Val #(W64 (model.nR : Int))))
    {{ (d : w64), RET #d; True }} := by
  wp_start
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_auto
  wp_apply math.rand.wp_Intn_pos (W64 (model.nR : Int) * W64 300 + W64 1)
    (by have := model.nR_le; have := model.nR_ge; word) as %w0 -
  try wp_auto
  iapply HΦ
  itrivial

/-! ## The orchestrator -/

theorem pendN_ep : (↑pendN : CoPset) ⊆ ⊤ \ epEop := by
  intro p hp
  have h1 := nclose_subseteq (nroot.@"remote") "pend" p hp
  rw [LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, ?_⟩
  unfold epEop epN
  intro h
  exact ndot_ne_disjoint nroot (show "remote" ≠ "epaxos" by decide) p ⟨h1, h⟩

theorem lintestN_ep :
    (↑EtcdGrove.lintest.lintestN : CoPset) ⊆ ⊤ \ (epEop ∪ ↑pendN) := by
  intro p hp
  change p ∈ (↑(nroot.@"lintest") : CoPset) at hp
  rw [LawfulSet.mem_diff, LawfulSet.mem_union, not_or]
  refine ⟨CoPset.mem_full, ?_, ?_⟩
  · unfold epEop epN
    intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "epaxos" by decide) p ⟨hp, h⟩
  · intro h
    have h1 := nclose_subseteq (nroot.@"remote") "pend" p h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "remote" by decide) p ⟨hp, h1⟩

theorem pendCtx_epS (γ : EpNames) (γp : PendNames) :
    pendCtx (Gg := hG.goose_globalGS) (epR γ) (epS0 (GF := GF)) γp =
      pendCtx (Gg := hG.goose_globalGS) (epR γ) (epS (GF := GF)) γp := rfl

theorem pendLib_epS (γp : PendNames) :
    pendLib (Gg := hG.goose_globalGS) (epS0 (GF := GF)) γp (epS0 (GF := GF)).M.init =
      pendLib (Gg := hG.goose_globalGS) (epS (GF := GF)) γp (epS (GF := GF)).M.init := rfl

/-- **Orch**, from `remote.Check`'s spec, with its premises on the store `epR γ` and its model
`epS` (`ModelDefs.lean`'s `epS_pendDec`, `epR_encOut_inj`). -/
theorem Orch.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_Check : github_com.mit_pdos.etcd_grove.examples.lib.remote.Check.spec (GF := GF) (hG := hG)
      (St := KvS) (I := EIn) (O := BStr)) :
    Orch.spec (GF := GF) (hG := hG) := by
  intro γ γp v hrb
  rw [pendCtx_epS, pendLib_epS]
  wp_start as ⟨#Hrepr, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave #Hrepr' := Hrepr
  iunfold epaxos_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, -, #Haddrs⟩
  try wp_auto
  wp_apply wp_WellFormed v EpCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true EpCfg.cfgWF]
  try wp_auto
  ihave #Hcc : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  wp_apply wp_Model as %m #Hm
  try wp_auto
  wp_apply (wp_Codec γ) as %cd #Hcd
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_apply math.rand.wp_Intn_pos (W64 2) (by decide) as %x %Hx
  wp_apply attempt.wp_proof as %d -
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  have hnc' : EpCfg.cfgD.clients.length < 2 ^ 31 := by
    have := EpCfg.cfgWF.nc_le
    simp only [epaxos_dist.Deployment.nc, epaxos_dist.maxClients] at this; omega
  have hlen' : sint.Z v.Clients'.len = EpCfg.cfgD.clients.length := by
    have h1 := Hal.1; have h2 := Hal.2
    word
  have hops0 : 0 ≤ sint.Z (W64 1 + x) := by word
  have hops : sint.Z (W64 1 + x) ≤ 2 := by word
  have hl31 : sint.Z v.Clients'.len < 2 ^ 31 := by rw [hlen']; omega
  have hprod : sint.Z v.Clients'.len * sint.Z (W64 1 + x) < 2 ^ 60 := by
    rw [hlen']
    have : (EpCfg.cfgD.clients.length : Int) * sint.Z (W64 1 + x) ≤ (EpCfg.cfgD.clients.length : Int) * 2 :=
      Int.mul_le_mul_of_nonneg_left hops (by omega)
    omega
  ihave #Hm' := EtcdGrove.lintest.isModel_const (epS (GF := GF)) m $$ Hm
  wp_apply wp_Check (epR γ) (EtcdGrove.lintest.LinFam.const epS) (epR.vals γ).dec γp m v.Clients'
    clientAddrs cd _ (W64 1 + x) d pendN_ep lintestN_ep
    (PendDecV.toF (epS_pendDec γ)) (epR_encOut_inj γ) (fun st => epR_timeless γ st) hrb hl31
    hops0 hprod 6 (by simp only [readTries]; word) $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    iapply (show ⊢ EtcdGrove.lintest.genSpec (GF := GF)
        (functions github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Gen [])
        (fun x => iprop(∃ i, ⌜x = (epR.vals (Gg := hG.goose_globalGS) γ).iv i⌝)) from wp_Gen)
  iapply HΦ
  itrivial

/-! ## The client machines -/

omit ρ bvi in
/-- A slot's update gives its `lin` (a read's persistently). -/
theorem slotUpd_lin (R : RBase GF KvS EIn EIn BStr) (i : EIn) (Φ : BStr → IProp GF) :
    slotUpd (Gg := hG.goose_globalGS) R i Φ ⊢ lin (Gg := hG.goose_globalGS) R i Φ := by
  unfold slotUpd
  split
  · exact .rfl
  · exact BI.intuitionistically_elim


theorem Client.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_Op : examples.epaxosnet.Op.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := EIn) (O := BStr)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro γ c v hc
  wp_start as ⟨#Hrepr, #Hci, #Hra, #Hmap⟩
  imod machineClockLb_min with #Hmclk
  ihave %Hlens := epaxos_dist.deployRepr_lens v _ $$ Hrepr
  ihave #Hrepr' := Hrepr
  iunfold epaxos_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, #Hreps, #Hcls⟩
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Htp : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  have hnc := EpCfg.cfgWF.nc_le
  simp only [epaxos_dist.Deployment.nc, epaxos_dist.maxClients] at hnc hc
  have hcw : uint.nat (W64 (c : Int)) = c := by word
  try wp_auto
  wp_apply wp_WellFormed v EpCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true EpCfg.cfgWF]
  try wp_auto
  have hlc : ¬ (uint.Z (W64 (EpCfg.cfgD.clients.length : Int)) ≤ uint.Z (W64 (c : Int))) := by word
  have hlc' : v.Clients'.len = W64 (EpCfg.cfgD.clients.length : Int) := by
    obtain ⟨-, -, h1, h2⟩ := Hlens
    simp only [epaxos_dist.Deployment.nc] at h1
    word
  rw [hlc', decide_eq_false hlc]
  try wp_auto
  wp_apply (wp_Now _) $$ [$Hmclk] as %t0 -
  ipersist t0
  ipersist c
  ipersist reps
  ipersist newClient
  ipersist op
  try wp_auto
  have hcn : c < clientAddrs.length := hc
  list_elem clientAddrs c as a
  have hca : a = clientAddrs.getD c [] := by
    simp [List.getD_eq_getElem?_getD, Ha_lookup]
  subst hca
  have hc0 : 0 ≤ sint.Z (W64 (c : Int)) := by word
  have hcl : sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by rw [hlc']; word
  simp only [hc0, hcl, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (c : Int))) clientAddrs _ _ hc0) $$ [] as -
  · iframe #; ipureintro; rw [show (sint.Z (W64 (c : Int))).toNat = c by word]; exact Ha_lookup
  try wp_auto
  ihave #Hreps' : (v.Replicas' ↦*□ replicaAddrs : IProp GF) $$ []
  · rw [replicaAddrs_eq_cfg]; iexact Hreps
  have hrl : v.Replicas'.len = W64 (model.nR : Int) := by
    have := model.nR_le
    obtain ⟨h1, h2, -, -⟩ := Hlens
    have := cfg_nr
    simp only [epaxos_dist.Deployment.nr] at h1
    word
  wp_apply (wp_Codec γ) as %cd #Hcd
  wp_apply attempt.wp_proof as %d -
  wp_apply wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (epR γ)) _ _ _ _ cd d
    (fun sys => iprop(⌜sys = interface.mkOk (go.GoType.SliceType go.string) #v.Replicas'⌝)) $$ [] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplit
  · -- the operation: `start(len(reps))`, then `Op` on the replicas' addresses
    iapply opMaybe_svcOp
    iapply opMaybe_ofValues
    unfold opMaybeV
    iintro %sys %i %Ψ
    iintro !> %Φr ⟨%Hsys, Hupd, -⟩ HΦr
    subst Hsys
    ihave HU := slotUpd_lin _ i Ψ $$ Hupd
    ihave HU := lin_opU γ i Ψ $$ HU
    simp only [epR.vals, ivE, inV, inE]
    wp_auto
    rw [hrl]
    try wp_auto
    wp_apply wp_startDelay as %dl -
    wp_apply (wp_Since _) $$ [$Hmclk] as %el -
    wp_if_destruct
    all_goals (try wp_apply wp_Sleep)
    all_goals
      wp_apply wp_Op γ v.Replicas' (W64 (c : Int)) i.1 (fun o => Ψ (bnd (outBytes o))) i.2 $$ [HU] as %o Ho
      · iframe #
        iframe HU
      iapply HΦr
      isplitr
      · itrivial
      icases Ho with (%Ho | ⟨%r, %Hr, HΨ⟩)
      · subst Ho
        iright
        ipureintro; rfl
      · obtain ⟨rfl, hlen⟩ := Hr
        ileft
        iexists bnd (outBytes r)
        iframe HΨ
        ipureintro
        rw [bnd_of (by omega)]
        rfl
  · -- the client's system: the replicas' addresses
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    ipureintro; rfl

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
end Perennial
