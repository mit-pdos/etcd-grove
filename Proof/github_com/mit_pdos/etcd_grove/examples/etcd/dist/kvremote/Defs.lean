/-
`kvremote`'s vocabulary (`examples/etcd/dist/kvremote`): the bytes its encoders append for each of
txnwork's types, every field in order in `enc`'s encodings, a slice as its length then its elements
(`cmpBytes`, `roptBytes`, `tOpBytes`, `cmpsBytes`, `tOpsBytes`, `nodeBytes`, `vrBytes`, `kvsBytes`,
`tResBytes`, `inputBytes`, `outputBytes`), over the model's records (`InM`, `OutM`, ...: an input's
and an output's slices as lists). (kv scw, 2026-12-05: the injectivity lemmas the codec's decoders
need are to be redone over these.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section bytes
variable [GooseExts]

open EtcdGrove.etcd_txnlin

/-- `encCmp`'s bytes. -/
def cmpBytes (c : Cmp) : List w8 :=
  encU64 c.Kind' ++ encU64 c.Result' ++ encStr c.Key' ++ encStr c.Val' ++ encU64 c.Num' ++ encStr c.End'

/-- `encROpt`'s bytes. -/
def roptBytes (o : ROpt) : List w8 :=
  encU64 o.Target' ++ encU64 o.Order' ++ encU64 o.Limit' ++ encBool o.KeysOnly'

/-- `encTOp`'s bytes. -/
def tOpBytes (o : TOp) : List w8 :=
  encU64 o.Kind' ++ encStr o.Key' ++ encStr o.Val' ++ encStr o.End' ++ encU64 o.Ign' ++
    roptBytes o.Opt' ++ encU64 o.Sub'

/-- `encCmps`'s bytes: the length, then each comparison's. -/
def cmpsBytes (cs : List Cmp) : List w8 := encU64 (W64 cs.length) ++ cs.flatMap cmpBytes

/-- `encTOps`'s bytes. -/
def tOpsBytes (os : List TOp) : List w8 := encU64 (W64 os.length) ++ os.flatMap tOpBytes

/-- `encNode`'s bytes. -/
def nodeBytes (n : NodeM) : List w8 := cmpsBytes n.cmps ++ tOpsBytes n.thn ++ tOpsBytes n.els

/-- `encVR`'s bytes. -/
def vrBytes (r : VR) : List w8 := encStr r.Val' ++ encU64 r.Mod' ++ encU64 r.Ver' ++ encU64 r.Create'

/-- A key-value's bytes (`encKVs`'s loop body). -/
def kvBytes (kv : KV) : List w8 := encStr kv.Key' ++ vrBytes kv.R'

/-- `encKVs`'s bytes. -/
def kvsBytes (kvs : List KV) : List w8 := encU64 (W64 kvs.length) ++ kvs.flatMap kvBytes

/-- `encTRes`'s bytes. -/
def tResBytes (r : TResM) : List w8 :=
  encU64 r.kind ++ encU64 r.n ++ encBool r.ok ++ kvsBytes r.kvs ++ encU64 r.count ++ encBool r.more

/-- **`EncInput`'s bytes**: every field, in order (a slice as its length, then its elements). -/
def inputBytes (x : InM) : List w8 :=
  encU64 x.kind ++ encStr x.key ++ encStr x.val ++ encStr x.end_ ++ encU64 x.ign ++
    roptBytes x.opt ++ cmpsBytes x.cmps ++ tOpsBytes x.thn ++ tOpsBytes x.els ++
    encU64 (W64 x.subs.length) ++ x.subs.flatMap nodeBytes ++ encBool x.prev

/-- **`EncOutput`'s bytes**: every field, in order. -/
def outputBytes (o : OutM) : List w8 :=
  encBool o.err ++ encU64 o.fail ++ encU64 o.rev ++ encU64 o.n ++ encBool o.ok ++
    encU64 (W64 o.res.length) ++ o.res.flatMap tResBytes ++ kvsBytes o.kvs ++ encU64 o.count ++
    encBool o.more ++ kvsBytes o.prev

end bytes

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
