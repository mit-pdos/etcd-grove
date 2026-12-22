/- Maintenance and two existing key writers sharing one registration.
The allocation is independent of the client heaps. Each writer owns
only its prefix. Maintenance needs no share of the KV state. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServiceCallsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net etcd_dist
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section start
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [π : NetProtoGS]

variable [G : GooseGlobalGS .hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The writer keeps exactly its prefix and the registrations it can use. -/
def maintWriterShare (c : ClusterNames) (pfx : GoString) (eps : List GoString) : IProp GF :=
  iprop(callerMembersAt (Gg := G) eps c.view ∗ ∃ γ : GName, kvPfx c.γk pfx γ ∗
    ghostVar γ (1 : Qp).half ([] : List EtcdKv))

private theorem pg_du_apart : ∀ (i j : Nat) (a b : GoString), i ≠ j →
    [putgetPfx, durablePfx][i]? = some a → [putgetPfx, durablePfx][j]? = some b → ¬ a <+: b := by
  intro i j a b hij ha hb
  match i, j, ha, hb with
  | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl hij
  | 0, 1, ha, hb | 1, 0, ha, hb =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
    subst ha hb
    decide
  | i + 2, _, ha, _ => simp at ha
  | _, j + 2, _, hb => simp at hb

/-- Split the two resources returned by `clusterStartDC_maint` into
the three workloads' inputs. The first line of the result is exactly
`RunMaint`'s registration precondition. -/
theorem maintMixed_start (c : ClusterNames) (d : Deployment) (boot : List LogEntry)
    (hlog : c.γk.log0 = [[], []]) (Hbf : BootFacts d boot) :
    ([∗list] n ∈ cmsD d, maintAddrAt (G := G) c n.client n.id) ∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ⊢ |={⊤}=>
      ([∗list] a ∈ d.members.map Member.client, ∃ mid : w64, maintAddrAt c a mid) ∗
      maintWriterShare c putgetPfx (d.members.map Member.client) ∗
      maintWriterShare c durablePfx (d.members.map Member.client) := by
  have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
  have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
  obtain ⟨hkvs, hch, -⟩ := bootSt_facts c.γk hlog (distPs d) _ hbl
  iintro ⟨#Hreg, Hkv⟩
  ihave #Hms := maintClientsAt_callers c d $$ Hreg
  imod (kvPfx_alloc (GF := GF) c.γk _ hkvs (fun cs h => by rw [hch] at h; simpa using h)
      [putgetPfx, durablePfx] pg_du_apart (fun _ _ => True) ⊤) $$ Hkv with ⟨%γh, %γs, %hl, -, H⟩
  rcases γs with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, γs⟩⟩⟩ <;> try (simp at hl; done)
  simp only [List.zip_cons_cons, List.zip_nil_right]
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H1, G1⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H2, G2⟩, -⟩
  imodintro
  isplitl []
  · iapply maintClientsAt_eps c d $$ Hreg
  unfold maintWriterShare
  isplitl [G1]
  · iframe Hms
    iexists g1; iframe G1
    iapply (kvPfx_of_H (GF := GF) c.γk putgetPfx g1 _ γh _ (fun _ => trivial)) $$ H1
  · iframe Hms
    iexists g2; iframe G2
    iapply (kvPfx_of_H (GF := GF) c.γk durablePfx g2 _ γh _ (fun _ => trivial)) $$ H2

end start

section calls
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
  [hG : HeapGS .hasLC GF] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [π : NetProtoGS] [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
  [go_etcd_io.etcd.cache.v3.Assumptions]
  [github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem maintWriterShare_calls (c : ClusterNames) (pfx : GoString) (eps : List GoString) :
    maintWriterShare (G := hG.goose_globalGS) c pfx eps ⊢ kvCallsShare pfx eps := by
  unfold maintWriterShare kvCallsShare callerMembersAt
  iintro ⟨#Hms, %γ, #Hpfx, Hhalf⟩
  iexists c.view, γ
  isplitl []
  · ipureintro; rfl
  isplitl []
  · iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ Hms
    iintro ⟨%mid, Ha⟩
    iapply kvViewAt_of_callerAddr _ c.view mid rfl $$ Ha
  iframe Hhalf
  iExactEq Hpfx; rfl

abbrev RunPutGet.mixedSpec (c : ClusterNames) : Prop :=
  ∀ (eps : GoSlice) (addrs : List GoString),
  Nonempty (client.WEnv GF) → threadBound GF ≤ 2 ^ 30 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗ maintWriterShare (G := hG.goose_globalGS) c putgetPfx addrs }}
    (App (Val (@! client.RunPutGet)) (Val #eps))
  {{ (r : client.Result), RET #r; levelTok 0 }}

abbrev RunDurable.mixedSpec (c : ClusterNames) : Prop :=
  ∀ (eps : GoSlice) (addrs : List GoString) (n : w64),
  0 ≤ sint.Z n →
  Nonempty (client.WEnv GF) → threadBound GF ≤ 2 ^ 30 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗ maintWriterShare (G := hG.goose_globalGS) c durablePfx addrs }}
    (App (App (Val (@! client.RunDurable)) (Val #eps)) (Val #n))
  {{ (r : client.Result), RET #r; levelTok 0 }}

/-- The client WPs are separate so each can be instantiated on its
own machine. The service at every address comes from the same cluster. -/
theorem wp_mixedClients (c : ClusterNames) :
    RunMaint.spec (GF := GF) (hG := hG) (fun a => iprop(∃ mid : w64, maintAddrAt c a mid)) ∧
    RunPutGet.mixedSpec (hG := hG) c ∧ RunDurable.mixedSpec (hG := hG) c := by
  refine ⟨wp_RunMaint_at ⟨c.γ, [], W64 0⟩ c.view none rfl, ?_, ?_⟩
  · intro eps addrs hV Htb hpl hAs
    iintro %Φ ⟨#Hp, Hlt, #Heps, Hsh⟩ HΦ
    ihave Hsh := maintWriterShare_calls c putgetPfx addrs $$ Hsh
    iapply (RunPutGet.wp_proofCalls wp_newClientKVW checked.wp_proof ended.wp_proof EtcdGrove.strconv.Itoa.wp_proof
      context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      EtcdGrove.Client.Close.wp_proof client.v3.kv.wp_Put client.v3.kv.wp_Get
      eps addrs hV Htb hpl hAs) $$ [$Hp $Hlt $Heps $Hsh] HΦ
  · intro eps addrs n hn hV Htb hpl hAs
    iintro %Φ ⟨#Hp, Hlt, #Heps, Hsh⟩ HΦ
    ihave Hsh := maintWriterShare_calls c durablePfx addrs $$ Hsh
    iapply (RunDurable.wp_proofCalls wp_newClientKVW checked.wp_proof ended.wp_proof durableKey.wp_proof
      durableValue.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      (EtcdGrove.WithPrefix.wp_proof EtcdGrove.getPrefix.wp_proof) EtcdGrove.Client.Close.wp_proof
      client.v3.kv.wp_Put client.v3.kv.wp_Get
      eps addrs n hn hV Htb hpl hAs) $$ [$Hp $Hlt $Heps $Hsh] HΦ

end calls

end Perennial.EtcdGrove.etcd_dist_client
end
