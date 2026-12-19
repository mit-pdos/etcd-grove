/- Boot the direct Maintenance, PutGet, and Durable programs in deployment
order. Each writer needs its own prefix. Maintenance can be repeated. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintClientBootLinked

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

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue etcdNetExtsC_hasReflect etcdNetExtsC_hasClock
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS


def mixedClientList [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (xs : List (MixedClient × state)) : List (Expr × state) :=
  xs.map fun x => (mixedClientProg d x.1, x.2)

def MixedClient.writerPrefix : MixedClient → Option GoString
  | .maint _ _ => none
  | .putget => some putgetPfx
  | .durable _ => some durablePfx

def mixedPrefixes (xs : List (MixedClient × state)) : List GoString :=
  xs.filterMap fun x => x.1.writerPrefix

private theorem mixedClientShares [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (c : ClusterNames) (d : Deployment) (xs : List (MixedClient × state))
    (hu : (mixedPrefixes xs).Nodup) :
    ([∗list] a ∈ d.members.map Member.client, ∃ mid : w64, maintAddrAt (G := G) c a mid) ∗
      (⌜putgetPfx ∈ mixedPrefixes xs⌝ -∗ maintWriterShare c putgetPfx (d.members.map Member.client)) ∗
      (⌜durablePfx ∈ mixedPrefixes xs⌝ -∗ maintWriterShare c durablePfx (d.members.map Member.client)) ⊢
    [∗list] x ∈ xs, mixedClientShare c d x.1 := by
  induction xs with
  | nil =>
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons x xs ih =>
    rcases x with ⟨w, σ⟩
    iintro ⟨#Hm, Hp, Hd⟩
    iapply BigSepL.bigSepL_cons.2
    cases w with
    | maint loops rounds =>
      isplitl []
      · iExactEq Hm; rfl
      iapply ih hu
      iframe Hm
      isplitl [Hp]
      · iExactEq Hp; rfl
      iExactEq Hd; rfl
    | putget =>
      change (putgetPfx :: mixedPrefixes xs).Nodup at hu
      obtain ⟨hno, ht⟩ := List.nodup_cons.mp hu
      isplitl [Hp]
      · ihave Hhead := Hp $$ []
        · ipureintro; exact List.mem_cons_self
        iExactEq Hhead; rfl
      iapply ih ht
      iframe Hm
      isplitl []
      · iintro %h; exact (hno h).elim
      iintro %h
      iapply Hd
      ipureintro; exact List.mem_cons_of_mem _ h
    | durable n =>
      change (durablePfx :: mixedPrefixes xs).Nodup at hu
      obtain ⟨hno, ht⟩ := List.nodup_cons.mp hu
      isplitl [Hd]
      · ihave Hhead := Hd $$ []
        · ipureintro; exact List.mem_cons_self
        iExactEq Hhead; rfl
      iapply ih ht
      iframe Hm
      isplitl [Hp]
      · iintro %h
        iapply Hp
        ipureintro; exact List.mem_cons_of_mem _ h
      iintro %h; exact (hno h).elim

/-- Allocate indexed shares in program order. Every occurrence of Maintenance
can reuse the registration. At most one client may use each writer prefix. -/
theorem mixedClientListBoot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (hlog : c.γk.log0 = [[], []])
    (xs : List (MixedClient × state)) (hu : (mixedPrefixes xs).Nodup)
    (hn : ∀ n σ, (MixedClient.durable n, σ) ∈ xs → 0 ≤ sint.Z n)
    (Hbl : ∀ x ∈ xs, (extLocal Fs.fsExt x.2.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    ([∗list] t ∈ cmsD d, maintAddrAt (G := G) c t.client t.id) ∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ⊢ |={⊤}=>
       ∃ Ps : Nat → IProp etcdDistGF,
         ⌜∀ (j : Nat) (m : Expr × state), (mixedClientList d xs)[j]? = some m →
           Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
         [∗list] j ↦ _m ∈ mixedClientList d xs, Ps j := by
  let Ps : Nat → IProp etcdDistGF := fun j =>
    match xs[j]? with
    | some x => mixedClientShare c d x.1
    | none => iprop(True)
  iintro H
  imod maintMixed_start c d boot hlog Hbf $$ H with ⟨#Hm, Hp, Hdur⟩
  imodintro
  iexists Ps
  isplitr
  · ipureintro
    intro j m hj
    rw [mixedClientList, List.getElem?_map] at hj
    cases he : xs[j]? with
    | none => simp [he] at hj
    | some x =>
      simp only [he, Option.map_some, Option.some.injEq] at hj
      subst m
      have hx := List.mem_of_getElem? he
      simp only [Ps, he]
      apply mixedClientBoot c d Hd Hfips x.1 _ x.2 (Hbl _ hx)
      intro n heq
      apply hn n x.2
      rw [← heq]
      exact hx
  rw [mixedClientList, BigSepL.bigSepL_map (Φ := fun j _ => Ps j) (l := xs)]
  ihave Hxs := mixedClientShares c d xs hu $$ [Hp Hdur]
  · iframe Hm
    isplitl [Hp]
    · iintro -; iexact Hp
    iintro -; iexact Hdur
  iapply (BigSepL.bigSepL_mono (fun {_ _} h => ?_)) $$ Hxs
  simp only [Ps, h]
  iintro Hx; iexact Hx

end etcd_dist
end EtcdGrove
end Perennial
end
