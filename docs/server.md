# Run Typeproof for a group

This is for whoever looks after a server for a research group or a university. You need a computer with Linux that stays on, and a name that leads to it, such as `latex.example.org`. The commands are for Ubuntu and Debian.

## Install it

```sh
sudo apt install bubblewrap cron curl rsync xz-utils
cd /opt
curl -L https://github.com/adamwax/typeproof/releases/download/v0.1.0/typeproof-0.1.0-linux-x86_64.tar.gz | sudo tar xz
sudo ln -sfn typeproof-0.1.0-linux-x86_64 typeproof
sudo useradd --system --home-dir /var/lib/typeproof --shell /usr/sbin/nologin typeproof
```

On an ARM processor, it is `linux-arm64` in place of `linux-x86_64`.

Put this into `/etc/systemd/system/typeproof.service`, with your own name in place of `latex.example.org`:

```ini
[Unit]
Description=Typeproof
Wants=network-online.target
After=network-online.target

[Service]
User=typeproof
ExecStart=/opt/typeproof/typeproof --home /var/lib/typeproof --name latex.example.org
StateDirectory=typeproof
StateDirectoryMode=0700
Restart=on-failure

[Install]
WantedBy=multi-user.target
```

This starts it now and whenever the computer starts, and shows what it says:

```sh
sudo systemctl enable --now typeproof
sudo journalctl --unit typeproof --follow
```

The first start downloads LaTeX and takes about a minute. If something is missing, it says what to type. After that, start it again with `sudo systemctl restart typeproof`.

## Let people in over HTTPS

Typeproof speaks only HTTP, and only with its own computer. A proxy on the same computer adds the HTTPS. If you have none yet, take Caddy, which also gets the certificate and renews it: `sudo apt install caddy`, from Ubuntu 24.04 and Debian 12 on. All that `/etc/caddy/Caddyfile` needs is this:

```
latex.example.org {
	reverse_proxy 127.0.0.1:8080
}
```

After `sudo systemctl reload caddy`, people can open https://latex.example.org.

nginx has to be told more. It has to let WebSockets through, which carry what people type, and a zip or a `git push` of up to 256 MB:

```nginx
map $http_upgrade $connection_upgrade {
    default upgrade;
    ''      close;
}

server {
    listen 443 ssl;
    server_name latex.example.org;
    ssl_certificate     /etc/ssl/own/cert.pem;
    ssl_certificate_key /etc/ssl/own/key.pem;
    client_max_body_size 300m;

    location / {
        proxy_pass http://127.0.0.1:8080;
        proxy_http_version 1.1;
        proxy_set_header Host $host;
        proxy_set_header X-Forwarded-Proto $scheme;
        proxy_set_header Upgrade $http_upgrade;
        proxy_set_header Connection $connection_upgrade;
        proxy_read_timeout 1h;
    }
}
```

## Choose who gets in

Whoever can open the page can make an account. Once everyone in your group has one, the proxy can keep others from making more. In Caddy, add this line to the block above:

```
respond /api/register "Ask Grace for an account." 403
```

In nginx, add this line before `location /`:

```nginx
location = /api/register { return 403 "Ask Grace for an account."; }
```

If someone forgets their password, this makes a new one for them:

```sh
sudo -u typeproof /opt/typeproof/typeproof reset-password --home /var/lib/typeproof NAME
```

## Know how much it can carry

What counts is how many people type at the same moment, each in a document of their own. We tried that on a small virtual server, with four processors of an AMD EPYC and 16 GB of memory, and with papers from arXiv that have 4 to 52 pages. Everyone typed 60 words a minute, with pauses to think:

| People who type at once | Half of all letters are on the page after | 95 % of them after |
| ---: | ---: | ---: |
| 5 | 0.3 seconds | 1.0 seconds |
| 10 | 0.7 seconds | 2.2 seconds |
| 20 | 1.2 seconds | 4.7 seconds |
| 30, with `--engine-memory 9000` | 2.0 seconds | 6.2 seconds |

Each document that someone types in keeps about 200 MB of memory. All of them together may take a third of what the computer has, or as many megabytes as `--engine-memory` says. If there is no room for another one, whoever types in it only sees whole new PDFs, and on a busy server that can take minutes.

Signing in keeps a processor busy for a second or two, so that nobody can guess passwords quickly. When 60 people do it at the same moment, the last of them waits for half a minute. Browsers stay signed in for 30 days.

On the disk, LaTeX and its packages take 200 MB in the beginning. A project takes what its files take, and keeps its last 20 PDFs.

## Back it up

Only `/var/lib/typeproof/data` has to be backed up. It has the accounts and the projects, with everything that anyone ever wrote. All the rest in `/var/lib/typeproof` can be downloaded or made again.

Some of its files belong together, so a copy that is made while people write can be useless. This script copies everything, stops Typeproof, copies what has changed meanwhile, and starts it again. Put it into `/usr/local/sbin/back-up-typeproof`, with the folder for your backups in place of `/srv/backup/typeproof`, and make it executable with `sudo chmod +x /usr/local/sbin/back-up-typeproof`:

```bash
#!/bin/bash
set -e
copy() { rsync --archive --delete --exclude 'projects/*/compile' --exclude 'projects/*/pdfs/*' /var/lib/typeproof/data/ /srv/backup/typeproof/; }
mkdir -p /srv/backup/typeproof
copy
trap 'systemctl start typeproof' EXIT
systemctl stop typeproof
copy
```

People can go on typing. Their pages keep what they type, and send it once Typeproof is back, after about a second.

To run this every night at three, put `0 3 * * * root /usr/local/sbin/back-up-typeproof` into `/etc/cron.d/typeproof`.

This brings the backup back:

```sh
sudo systemctl stop typeproof
sudo rsync --archive --delete /srv/backup/typeproof/ /var/lib/typeproof/data/
sudo systemctl start typeproof
```

Pages that are open then show what was in the backup, say so, and offer the text that they had as a file. Whoever has signed in since the backup gets the sign-in page instead, without that offer.

## Update it

Make a backup, and put it aside under the number of the version that you have, so that the next one does not overwrite it: `sudo rsync --archive --delete /srv/backup/typeproof/ /srv/backup/typeproof-0.1.0/`. Then type the lines with `cd`, `curl` and `ln` from above again, with the number of the new version, and after them `sudo systemctl restart typeproof`. The new version first gets LaTeX ready again, which takes about 20 seconds. People can go on typing meanwhile, and their pages then load the new version by themselves.

Each version can read what all earlier ones have written, but not the other way round. To go back to an earlier version, let `/opt/typeproof` lead to its folder again with `ln`, and bring back the backup that you put aside, with `/srv/backup/typeproof-0.1.0/` in place of `/srv/backup/typeproof/`.

## What a document can do

LaTeX is a programming language, so whoever writes a document writes a program that runs on your server. Typeproof runs it in a sandbox, which bubblewrap makes. In there, it has no network, sees no other programs, and can read only its own project, LaTeX, and the libraries of the system. It can write only into a folder of its project. If it takes more than 4 minutes, 2 GB of memory or 256 MB of disk, it is stopped.

Typeproof itself runs as the user `typeproof`, who can change nothing but `/var/lib/typeproof`.
