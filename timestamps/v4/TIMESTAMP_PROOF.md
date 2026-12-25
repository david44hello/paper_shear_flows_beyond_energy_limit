# Cryptographic Timestamp Proof — paper_shear_flows_beyond_energy_limit (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_shear_flows_beyond_energy_limit (v4)`
- **Proof Package Generated:** `2026-12-25 10:50:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e625373bd877ab138e584e4071d370d9f922a144d3c00b69eea35cd9e56ecad4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 10:50:25 UTC** (signed by DigiCert, serial `0xA0FD067C5343B7C6E7876FDA04F5365D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 10:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `shear_flows_beyond_energy_limit_v4.pdf` | 1,432,477 | `3e594f36ebe94b8dc5255c19e0f91692c4007751fc77d76eb8d2b7fc4c0e4f0b` |
| `shear_flows_beyond_energy_limit_v4.tex` | 189,520 | `c2f22bfdd1855bf6ac92bd0077e28f9efc054deea0e2821c97eab83abe9b4140` |
| `shear_flows_beyond_energy_limit_v4_source.zip` | 1,060,683 | `36dc61e205e3e2e357ea26ccb2ec31cb08375556de75b4798fe030fec4073472` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e625373bd877ab138e584e4071d370d9f922a144d3c00b69eea35cd9e56ecad4`) at **`2026-12-25 10:50:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `shear_flows_beyond_energy_limit_v4.pdf.tsr` certifies `shear_flows_beyond_energy_limit_v4.pdf` (SHA-256 `3e594f36ebe94b8dc5255c19e0f91692c4007751fc77d76eb8d2b7fc4c0e4f0b`) at **`2026-12-25 10:50:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e625373bd877ab138e584e4071d370d9f922a144d3c00b69eea35cd9e56ecad4`) — **Pending Bitcoin confirmation — submitted 2026-12-25 10:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `shear_flows_beyond_energy_limit_v4.pdf.ots` certifies `shear_flows_beyond_energy_limit_v4.pdf` (SHA-256 `3e594f36ebe94b8dc5255c19e0f91692c4007751fc77d76eb8d2b7fc4c0e4f0b`) — **Pending Bitcoin confirmation — submitted 2026-12-25 10:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25626908
- **GitHub:** https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25626908`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_shear_flows_beyond_energy_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `shear_flows_beyond_energy_limit_v4.pdf` and `shear_flows_beyond_energy_limit_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
