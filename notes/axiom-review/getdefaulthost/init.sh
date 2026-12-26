#!/usr/bin/bash
export PATH=/usr/bin:/usr/sbin
mount -t proc proc /proc; mount -t sysfs sys /sys; mount -t devtmpfs dev /dev; mount -t tmpfs tmp /tmp
for m in dummy ip_tunnel mpls_router mpls_iptunnel phonet can-dev can vcan can-gw; do insmod /mods/$m.ko || echo "no $m"; done
uname -a
[ -x /extra.sh ] && /extra.sh
/t.test -test.v -test.timeout 20m; echo "EXIT $?"
[ -x /post.sh ] && /post.sh
dmesg 2>/dev/null | grep -iE "warn|oops|bug:" | head
echo o > /proc/sysrq-trigger; sleep 5
