/- Direct machine boots for the generated Maintenance and key-writing
clients. These programs call the workloads on the deployment's member
addresses and do not depend on a Maintenance tag in the Go dispatcher. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AdequacyClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMixedLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist_client

inductive MixedClient where
  | maint (loops rounds : w64)
  | putget
  | durable (n : w64)

/-- The three actual calls after package initialization. -/
def mixedClientProg [GooseExts] [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) (w : MixedClient) : Expr :=
  client.initialize' #() ;;
  (match w with
  | .maint loops rounds =>
    App (App (App (Val (@! client.RunMaint)) (nodesLitE (d.members.map Member.client))) (Val #loops)) (Val #rounds)
  | .putget => App (Val (@! client.RunPutGet)) (nodesLitE (d.members.map Member.client))
  | .durable n => App (App (Val (@! client.RunDurable)) (nodesLitE (d.members.map Member.client))) (Val #n)) ;; #()

/-- The client list for the mixed deployment. The first machine is the
Maintenance runner. The other machines exercise their own prefix. -/
def mixedClients [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (loops rounds n : w64) (σm σp σd : state) : List (Expr × state) :=
  [(mixedClientProg d (.maint loops rounds), σm), (mixedClientProg d .putget, σp),
   (mixedClientProg d (.durable n), σd)]

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue etcdNetExtsC_hasReflect etcdNetExtsC_hasClock
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

def mixedClientShare [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames) (d : Deployment) :
    MixedClient → IProp etcdDistGF
  | .maint _ _ => iprop([∗list] a ∈ d.members.map Member.client, maintAddrAny c a)
  | .putget => maintWriterShare c putgetPfx (d.members.map Member.client)
  | .durable _ => maintWriterShare c durablePfx (d.members.map Member.client)

set_option maxHeartbeats 2200000 in
theorem mixedClientBoot (hhost : netutil.GetDefaultHost.law) [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off)
    (w : MixedClient) (hn : ∀ n, w = .durable n → 0 ≤ sint.Z n) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (mixedClientProg d w) σ (mixedClientShare c d w) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  have hm : orchMachinePure (GF := etcdDistGF) :=
    ⟨etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds,
      by rw [hT]; unfold etcdThreads; omega, by unfold etcdSteps at hrb; omega,
      EtcdGrove.rpctypesEtcdError_asTarget⟩
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  icases (threadTok_level0 (GF := etcdDistGF)).1 $$ Htok with ⟨Hlt, -⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) client.regQs client_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) client.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (client.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold mixedClientProg
  wp_apply (client.wp_initialize' Hfips ((congrFun hE _).trans Hbl) hhost _ client.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  obtain ⟨hmnt, hpg, hdur⟩ := wp_mixedClients (hG := hG) c
  have hpl := members_plain Hd
  have hok : ∀ ep ∈ d.members.map Member.client, addrOk ep = true := by
    intro ep hep
    obtain ⟨m, hmem, rfl⟩ := List.mem_map.1 hep
    apply Hd.addrs.2
    simp only [Deployment.addrs]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hmem, by simp⟩)
  cases w
  all_goals
    wp_bind (nodesLitE (d.members.map Member.client))
    iapply wp_nodesLitE
    iintro %sl Hsl
    imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  · rename_i loops rounds
    wp_apply (hmnt sl _ loops rounds hm.1 (Nat.le_trans hm.2.1 (by decide)) hpl.1 hok) $$ [Hlt Hshare] as %r -
    · iframe Hlt Hsl
      iExactEq Hshare; rfl
    ipureintro; rfl
  · wp_apply (hpg sl _ hm.1 (Nat.le_trans hm.2.1 (by decide)) hpl hm.2.2.2) $$ [Hlt Hshare] as %r -
    · iframe Hlt Hsl
      iExactEq Hshare; rfl
    ipureintro; rfl
  · rename_i n
    wp_apply (hdur sl _ n (hn n rfl) hm.1 (Nat.le_trans hm.2.1 (by decide)) hpl hm.2.2.2) $$ [Hlt Hshare] as %r -
    · iframe Hlt Hsl
      iExactEq Hshare; rfl
    ipureintro; rfl

set_option maxHeartbeats 2200000 in
/-- Supply the entire non-crashing client side of the cluster boot. -/
theorem mixedClientsBoot (hhost : netutil.GetDefaultHost.law) [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (hlog : c.γk.log0 = [[], []])
    (loops rounds n : w64) (hn : 0 ≤ sint.Z n) (σm σp σd : state)
    (Hbl : ∀ σ ∈ [σm, σp, σd], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    ([∗list] t ∈ cmsD d, maintAddrAt (G := G) noFloor c t.client t.id) ∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ⊢ |={⊤}=>
       ∃ Ps : Nat → IProp etcdDistGF,
         ⌜∀ (j : Nat) (m : Expr × state), (mixedClients d loops rounds n σm σp σd)[j]? = some m →
           Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
         [∗list] j ↦ _m ∈ mixedClients d loops rounds n σm σp σd, Ps j := by
  let Ps : Nat → IProp etcdDistGF := fun j => mixedClientShare c d (match j with
    | 0 => .maint loops rounds | 1 => .putget | _ => .durable n)
  iintro H
  imod maintMixed_start c d boot hlog Hbf $$ H with ⟨#Hm, Hp, Hd'⟩
  imodintro
  iexists Ps
  isplitr
  · ipureintro
    intro j m hj
    match j with
    | 0 =>
      simp only [mixedClients, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst m
      exact mixedClientBoot hhost c d Hd Hfips (.maint loops rounds) (by intros; contradiction) σm (Hbl _ (by simp))
    | 1 =>
      simp [mixedClients] at hj
      subst m
      exact mixedClientBoot hhost c d Hd Hfips .putget (by intros; contradiction) σp (Hbl _ (by simp))
    | 2 =>
      simp [mixedClients] at hj
      subst m
      exact mixedClientBoot hhost c d Hd Hfips (.durable n) (by rintro _ h; cases h; exact hn) σd (Hbl _ (by simp))
    | j + 3 => simp [mixedClients] at hj
  unfold mixedClients
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iExactEq Hm; rfl
  iapply BigSepL.bigSepL_cons.2
  isplitl [Hp]
  · iExactEq Hp; rfl
  iapply BigSepL.bigSepL_singleton.2
  iExactEq Hd'; rfl

end etcd_dist
end EtcdGrove
end Perennial
end
