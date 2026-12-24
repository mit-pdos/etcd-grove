# Probe response on a time encoding error

The proof of `probing.NewHandler` needs to distinguish the handler returning
from net/http finishing a request. `(*httpHealth).ServeHTTP` ignores the
result of `json.NewEncoder(w).Encode(Health{OK: true, Now: time.Now()})`.
The encoder can fail before it calls the writer. The handler then returns
normally with an untouched response writer. Go 1.27.3's HTTP/1.1 server
calls `WriteHeader(StatusOK)` in `(*response).finishRequest` if the
handler has not already committed a response.

The test uses the actual handler and an HTTP/1.1 server. It counts calls
at the handler boundary and reads the final client response. The second
run uses a synthetic local zone with a 24-hour offset. This is outside
the range representable in RFC 3339. Go reads it from TZ at startup.
The test never writes the Go `time.Local` variable.

Run from the repository root on the VM after generating the etcd translation.

```sh
set -eu
f=$PWD/notes/axiom-review/probe-response/probe_test.go
d=$(mktemp -d)
printf '%s\n' 'Zone Test/Offset 24:00 - MAX' > "$d/zone"
zic -d "$d" "$d/zone"
cd .lake/goose/etcd/server
for zone in UTC "$d/Test/Offset"; do
  TZ="$zone" GOTOOLCHAIN=go1.27.3 go test -v -count=1 "$f"
done
```

On 2026-12-23 with probing a49e3df8f510, the UTC run had one handler
write and 51 bytes. The offset run had zero writes and zero bytes.
Both returned HTTP 200. The exact length of the timestamp can vary.

`http.handlerDoneP` currently permits an uncommitted writer only on panic.
A proof for the real handler should account for normal return without a
write, retaining the empty headers and permission for the server to send
the empty 200. The probe protocol accepts every byte sequence at status
200. The handler also needs a codec for `probing.Health` that handles
`time.Time` and can report a marshal failure. This case is evidence about
the Go boundary. It does not establish a contradiction in Lean or a crash
in etcd.
