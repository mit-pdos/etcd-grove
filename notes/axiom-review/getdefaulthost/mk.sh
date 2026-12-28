set -e
cd "$(dirname "$0")"; rm -rf r; mkdir -p r/{proc,sys,dev,tmp,mods,usr/bin,usr/sbin}
ln -s usr/bin r/bin; ln -s usr/sbin r/sbin; ln -s usr/lib r/lib; ln -s usr/lib64 r/lib64; mkdir -p r/usr/lib r/usr/lib64
for m in dummy ip_tunnel mpls_router mpls_iptunnel phonet can-dev can vcan can-gw; do f=$(find x -name $m.ko.zst); zstd -qdc $f > r/mods/$m.ko; done
for b in bash mount ip insmod uname sleep grep dmesg head cat timeout; do p=$(command -v $b); p=$(readlink -f $p); cp $p r/usr/bin/$b
 for l in $(ldd $p 2>/dev/null | grep -oE '/[^ ]+'); do d=r$(dirname $l); mkdir -p $d; cp -L --update=none $l $d/ || true; done; done
cp init.sh r/init; chmod +x r/init; cp t.test r/
for x in "$@"; do cp $x r/; chmod +x r/$(basename $x); done
(cd r && find . | cpio -o -H newc 2>/dev/null) | gzip -1 > initrd.gz
