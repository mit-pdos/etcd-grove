# `authpb.User` and `authpb.Role`: four codec axioms proved, with a bound on stored records (#91, landing B2)

**Status 2026-12-23: approved in kind (coordinator-E, #91 7992659175; the seven cached-size lines, 7993879213). Still to be approved: the
rows of section 4.** It closes the gap `../marshalirr-size/` left: `proto.MarshalUser` and `proto.MarshalRole` promised a return with no
premise on the size, and Go's `Marshal` panics from 2^48 bytes on (Go test `examples/axiomcx/marshaluserbig`).

## 1. What is proved
`proto.{MarshalUser,UnmarshalUser,MarshalRole,UnmarshalRole}.wp_proof` are theorems over the translated codec. `auth.userEncode` and
`auth.roleEncode`, opaque until now, are the generated encoders. The two marshal specs take one new premise, the encoding shorter than
2^48 bytes. It is a real restriction on a caller; the auth store, the only caller, proves it (section 2).

## 2. Where the store gets the bound
The store marshals a stored record again with one request's field changed, so it needs two bounds:
1. **The stored record**: at most `bboltEntryMax` = 2^31-17 bytes (`schema.authBucketsAre`, for every user and role). bbolt refuses a
   longer entry and the backend exits on the refusal, so `batchTxBuffered.UnsafePut`'s post says a put that returned was within it.
2. **The request's field**: at most `auth.reqFieldMax` = 2^32 bytes (`userAddReqIs`, `userChangePasswordReqIs`, `roleGrantPermissionReqIs`).
   The request is a committed entry's; the log invariant (`entryPutsOk`) now says a normal entry's data is at most 2^27 bytes, which
   `processInternalRaftRequestOnce` checks before it proposes. `apply.irrDecodeLe` carries the length to the apply side.

**coordinator-E's condition** (an exported result that takes these request predicates from anywhere but the apply side comes back): met. The
lemmas that introduce them are called only in `apply/IrrDecoded.lean`, for `MustUnmarshalMessage` on a committed entry's bytes. The gRPC
side has its own `recv`, which does not give them.

## 3. `bootstrap.wp_proofRestart`: what changes in its meaning
Its text is the same. It reaches `authBucketsAre` in two places:
- **The premise on the member's own backend image** (`imageRestAt`) is at the start's auth state, which has no user and no role
  (`authBucketsAt_st0_empty`): the bound is about nothing there, and the premise means what it did.
- **The snapshot directory's certificate** (`srvImageM`, at the log's auth state) is taken and given back. The axiom assumes the bound of the files
  it is given and promises it of those it leaves. `bootstrap` puts no new snapshot file there: its cleaner removes `db.tmp.*`, and the
  recovery renames a `.snap.db` out to `db`. So the promise is about files the precondition covered. Read, not proved.

## 4. Trust rows and top-level statements
To be filled in from the final build.
