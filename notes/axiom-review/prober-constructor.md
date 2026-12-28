# NewProber, Remove and RemoveAll over the real Go bodies

At probing a49e3df8f510, the prober mutex owns the targets map. Every
entry carries the right to close its stop channel once, the read-only
channel field, and a live status mutex protecting its measurements.
The status lock matters even to a caller that only adds peers. AddHTTP
rejects a duplicate id and the subsequent Status can hand the monitor
the existing target. A proof that kept only the channel could accept a
map containing a target with no usable status.

Remove closes before deleting, both while holding the mutex. RemoveAll
walks an unchanged Go map. Its proof tracks the remaining close rights
in a second, logical map. The range keys are distinct, so the entry at
each future index still has its original right. At the end the code
installs a fresh empty map before unlocking. A missing id reads the
persistent ErrNotFound cell retained by package initialization.

The immutable tr field carries the same interface supplied by the caller.
The two Transport.Start call sites derive non-nil interfaces from their
peer round trippers. A typed nil interface payload is a separate concern.
The existing rtProbeOk requirement on addPeerToProber still requires
http.transportOk of the underlying transport. Neither NewProber nor the
two removal methods asserts that a round trip will succeed.

The non-nil premise rules out reading DefaultTransport at these call
sites. Goose checks both branches and rejects a reference to a skipped
variable even there. The prerequisite net/http change translates the
real initializer with its dialer and proves it independently.

## Remaining trust

The opaque newProberRet proposition is replaced with the field and locks.
The only remaining consumer of this representation in a trusted statement
is addPeerToProber. Its body still covers starting a target, HTTP traffic,
and the monitoring goroutine. It still needs the nonempty URL list,
plain peer URLs, usable transport, logger and one-label histogram.
The NewHandler axiom has no use of the prober. Its separate HTTP writer
issue is recorded in [the handler test](probe-response/README.md).

The previous review in [prober-roundtripper.md](prober-roundtripper.md)
describes the historical opaque boundary. Its item 4 reverses the two
steps of Remove. Both happen under the same mutex.
