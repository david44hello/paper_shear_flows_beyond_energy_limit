# Cryptographic Timestamp Proof — paper_shear_flows_beyond_energy_limit (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_shear_flows_beyond_energy_limit (v2)`
- **Proof Package Generated:** `2026-12-24 03:54:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `59304f74829925eab0b224c8dd43d89214ad0ad94a67f52e50044611479bb47e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:54:17 UTC** (signed by DigiCert, serial `0x6DA54DA64D513392817F34635C99AF33`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `shear_flows_beyond_energy_limit_v2.pdf` | 846,435 | `1f4f775aa56e6596c28d83f332f9b1f9a9dc09c65560cd2414a01eca91e338e1` |
| `shear_flows_beyond_energy_limit_v2.tex` | 135,104 | `07a91269e81779a9b69a2450fe34e254c85666f73d8c72c831aa5f4cca0a115c` |
| `shear_flows_beyond_energy_limit_v2_source.zip` | 77,166 | `f5d4e25be5660c23d6f796b0b908ddfba20e4179b551cd176911a1579e9ad783` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `59304f74829925eab0b224c8dd43d89214ad0ad94a67f52e50044611479bb47e`) at **`2026-12-24 03:54:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `shear_flows_beyond_energy_limit_v2.pdf.tsr` certifies `shear_flows_beyond_energy_limit_v2.pdf` (SHA-256 `1f4f775aa56e6596c28d83f332f9b1f9a9dc09c65560cd2414a01eca91e338e1`) at **`2026-12-24 03:54:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `59304f74829925eab0b224c8dd43d89214ad0ad94a67f52e50044611479bb47e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `shear_flows_beyond_energy_limit_v2.pdf.ots` certifies `shear_flows_beyond_energy_limit_v2.pdf` (SHA-256 `1f4f775aa56e6596c28d83f332f9b1f9a9dc09c65560cd2414a01eca91e338e1`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25581561
- **GitHub:** https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25581561`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_shear_flows_beyond_energy_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `shear_flows_beyond_energy_limit_v2.pdf` and `shear_flows_beyond_energy_limit_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
